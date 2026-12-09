# TimedActionsExample.TimedActions

## Object structure

```mermaid
---
title: TimedActions — Object structure
---
flowchart TD
  o0["root · TimedActionsExample.A · SRP ceiling 1"]
  o1["root.b · TimedActionsExample.B · SRP ceiling 2"]
  o0 -->|"contains"| o1
  o1 -. "peer (Ref)" .-> o0
```

## Message interactions

```mermaid
---
title: TimedActions — Message interactions
---
flowchart TD
  startup["Startup"]
  m0["root.run"]
  m1["root.a1"]
  m2["root.b.b1"]
  startup --> m0
  m0 -. "async · after (seconds 1) · before (milliseconds 100)" .-> m2
  m1 -. "async · after (seconds 1) · before (milliseconds 100)" .-> m2
  m2 -. "async · after (milliseconds 500) · before (milliseconds 200)" .-> m1
```
