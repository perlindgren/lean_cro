# SharedResourceExample.SharedResources

## Object structure

```mermaid
---
title: SharedResources — Object structure
---
flowchart TD
  o0["root · SharedResourceExample.A · SRP ceiling 2"]
  o1["root.b · SharedResourceExample.B · SRP ceiling 2"]
  o0 -->|"contains"| o1
  o1 -. "peer (Ref)" .-> o0
```

## Message interactions

```mermaid
---
title: SharedResources — Message interactions
---
flowchart TD
  startup["Startup"]
  m0["root.run"]
  m1["root.a1"]
  m2["root.b.b1"]
  m3["root.a1.action1"]
  m4["root.b.b1.action1"]
  startup --> m0
  m0 -->|"sync"| m1
  m1 -. "async · after (seconds 1) · before (milliseconds 100)" .-> m3
  m2 -. "async · after (milliseconds 500) · infinite deadline" .-> m4
  m3 -->|"sync"| m2
  m4 -->|"sync"| m1
```
