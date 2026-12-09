#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "queue_generated.h"

static uint64_t now_us;
static uint64_t baseline_us;

static bool read_clock(uint64_t *time) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0)
        return false;
    *time = (uint64_t)now.tv_sec * UINT64_C(1000000) + (uint64_t)now.tv_nsec / 1000;
    return true;
}

void post(void (*target)(uint32_t), uint64_t delay_us, uint32_t payload) {
    if (delay_us > UINT64_MAX - baseline_us) {
        fputs("native backend: release time overflow\n", stderr);
        exit(1);
    }
    if (!queue_enqueue(target, baseline_us + delay_us, payload)) {
        fputs("native backend: pending queue full\n", stderr);
        exit(1);
    }
}

int64_t signed_count(uint32_t bits) {
    return bits <= INT32_MAX ? (int64_t)bits : (int64_t)bits - INT64_C(4294967296);
}

#include "native_generated.h"

static bool wait_for(uint64_t delay_us) {
    struct timespec remaining = {
        .tv_sec = (time_t)(delay_us / 1000000),
        .tv_nsec = (long)(delay_us % 1000000) * 1000
    };
    while (nanosleep(&remaining, &remaining) != 0) {
        if (errno != EINTR)
            return false;
    }
    return true;
}

int main(int argc, char **argv) {
    bool virtual_time = argc == 3 && strcmp(argv[1], "--ticks") == 0;
    unsigned long long ticks = 0;
    if (virtual_time) {
        char *end;
        errno = 0;
        ticks = strtoull(argv[2], &end, 10);
        if (errno || end == argv[2] || *end || argv[2][0] == '-')
            virtual_time = false;
    }
    if (argc != 1 && !virtual_time) {
        fputs("usage: native program [--ticks N]\n", stderr);
        return 2;
    }
    if (!virtual_time && !read_clock(&now_us)) {
        perror("clock_gettime");
        return 1;
    }
    baseline_us = now_us;
    startup();
    fflush(stdout);
    while (!virtual_time || ticks != 0) {
        size_t slot = queue_next();
        if (slot == QUEUE_CAPACITY)
            break;
        uint64_t release = queue_slots[slot].release;
        if (virtual_time) {
            if (release > now_us)
                now_us = release;
        } else {
            for (;;) {
                if (!read_clock(&now_us)) {
                    perror("clock_gettime");
                    return 1;
                }
                if (now_us >= release)
                    break;
                if (!wait_for(release - now_us)) {
                    perror("nanosleep");
                    return 1;
                }
            }
        }
        struct queue_entry entry = queue_take(slot);
        baseline_us = entry.release;
        queue_dispatch(entry);
        fflush(stdout);
        if (virtual_time)
            --ticks;
    }
    return 0;
}
