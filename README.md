# Batched Rational Switch · First-opening lower bounds

This is the frozen Lean 4 development for the communication lower bounds (R6). Start at [EndToEnd.lean](EndToEnd.lean) in namespace `R6.R3.Standard`. [R6Execution.lean](R6Execution.lean) imports the execution layer.

We consider 128 independent commitments with 131,072 native leaves of 256 bytes per root. One uniform evaluation point is common to all roots. Commitments, point and answers are public input. With a per-run budget of 2^40, the following are conditional lower bounds on the worst-case number of **additional proof bytes**.

| Theorem | Security premise | Prime | Bytes |
| --- | --- | ---: | ---: |
| `babySnapshot` | First-snapshot readability | 2013265921 | 1,579,580 |
| `koalaSnapshot` | First-snapshot readability | 2130706433 | 1,584,103 |
| `babyBinding` | Two-opening binding | 2013265921 | 398,129 |
| `koalaBinding` | Two-opening binding | 2130706433 | 399,302 |

Each theorem takes a Standard instance, at least 99% honest acceptance in budget, its own risk bound for the designated experiments, and a proof-length cap in bits bounded by eight times the byte cap. The snapshot and binding hypotheses are separate.

## Reproduce

Use Lean 4.36.0 via elan, the checked-in Lake manifest and Python 3.11 or newer. Install the pinned dependencies or use a matching cache. From the repository root run

```sh
python3 -B verify.py
lake exe cache get
python3 -B verify.py --build
```

The first command checks file digests and the recorded audit. The last runs `lake build` and `lake env lean -DwarningAsError=true Audit.lean` and compares the fresh report. [Audit.lean](Audit.lean) checks the axiom dependencies of 35 named declarations and scans all 2,919 constants from 84 project modules, including generated and private declarations. The allowlist is `propext`, `Classical.choice`, and `Quot.sound`. [build.txt](build.txt) is the original isolated compilation log. The repository contains no compiled cache.

## Proof map

* [StdOrder.lean](StdOrder.lean) and [Instance.lean](Instance.lean) connect the ordered native tree calls to the honest prefix. [OraclePrefix.lean](OraclePrefix.lean) accounts for fresh coordinates.
* [Ledger.lean](Ledger.lean), [Frozen.lean](Frozen.lean) and [Executable.lean](Executable.lean) cover registration order, the frozen log and query accounting.
* [ByKey.lean](ByKey.lean) and [SnapshotSim.lean](SnapshotSim.lean) treat the first-snapshot premise with a weak path-readability predicate.
* [PairPlan.lean](PairPlan.lean) and [Square.lean](Square.lean) connect the two-run experiment and its conditional probability calculation.
* [EndToEnd.lean](EndToEnd.lean) specializes the communication count to the four integer results.

## Scope

The uniform public compression function and permutation are independent. The formal model includes parameters for field data, encodings, anchor weights, slot recognition, accounting, prover and verifier. It assumes completeness and the corresponding security bounds. The full transcript parser, the derivation of these premises for the paper protocols, concrete hash implementations and Rust binaries are outside this development.

Research by Yanzhao Wang with AI assistance. AI performed most mathematical development, programming and drafting.
