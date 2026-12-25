import R6Execution
import Lean
open Lean
set_option maxHeartbeats 0
#print axioms R6.R3.Standard.prefixOrder
#print axioms R6.R3.Standard.paidPrefix
#print axioms R6.R3.Standard.accepts_iff
#print axioms R6.R3.Standard.replayCheck
#print axioms R6.R3.Standard.prefixCertificate
#print axioms R6.R3.Standard.snapshotInequality
#print axioms R6.R3.Standard.bindingInequality
#print axioms R6.R3.Standard.babySnapshot
#print axioms R6.R3.Standard.babyBinding
#print axioms R6.R3.Standard.koalaSnapshot
#print axioms R6.R3.Standard.koalaBinding
#print axioms R6.R3.Protocol.byKey
#print axioms R6.R3.Protocol.exactKeyMass
#print axioms R6.R3.Protocol.singleCharged
#print axioms R6.R3.Protocol.square
#print axioms R6.R3.Protocol.pairWitness
#print axioms R6.R3.Protocol.paidPaired_iff
#print axioms R6.R3.Protocol.planRawLog
#print axioms R6.R3.Protocol.pairLog
#print axioms R6.R3.Protocol.marginal
#print axioms R6.R3.Protocol.budgetReads
#print axioms R6.R3.Protocol.simCost
#print axioms R6.R3.Protocol.simPair
#print axioms R6.R3.Machine.fresh
#print axioms R6.R3.PrefixPlan.coordinate
#print axioms R6.R3.StdTree.forestPrefix
#print axioms R6.R3.StdTree.ordered
#print axioms R6.R3.coinsArm
#print axioms R6.R3.actualKernel
#print axioms R6.R3.directory_bound
#print axioms R6.R3.snapRead_subset
#print axioms R6.R3.nativeAnchor_apply
#print axioms R6.R3.leafPack_slot
#print axioms R6.R3.buildRun_wrapMeter
#print axioms R6.R3.VerifyTree.synchronized

/- All project constants, including compiler-generated declarations and
private lemmas. No environment-wide scan of third-party declarations. -/
run_cmd do
  let env ← getEnv
  let targets : List String := ["ActualArm","Admission","Admit","AnchorSample","Anchors","Arms","BandLayout","BatchedR6","BindingAnchor","BindingBound","Bits","BitsFixed","Bounds","BudgetSim","ByKey","ByKeyReplay","ByLabel","Clean","Coins","Communication","ConcreteArms","CoupledBinding","EndToEnd","Events","Executable","Execution","Experiment","FiberLayout","FiberSize","Forest","ForestPrefix","ForestRegular","Frozen","Hyper","Instance","JointRoots","KernelDraw","LeafBytes","Ledger","LedgerCount","Marginal","MaskReplay","Mass","Meter","Native","NativePrefix","NativeTrace","NativeWire","OraclePrefix","Pair","PairPlan","PlanCost","Point","PrePlan","PrefixAddress","PrefixMachine","R6Execution","RS","RSFresh","RawCharge","Readback","Record","Registration","Reorder","Replay","Retain","SameLeaves","SelectLabels","Site","SnapshotBound","SnapshotPath","SnapshotSim","Square","Stages","StdBytes","StdCoverage","StdForest","StdOrder","StdProgram","StdRun","StdSlices","StdSlots","Swap","UniformArm"]
  let mut total := 0
  for name in targets do
    let some i := env.header.moduleNames.idxOf? (Name.mkSimple name)
      | throwError "missing import {name}"
    let mut n := 0
    for key in env.header.moduleData[i]!.constNames do
      let ax ← collectAxioms key
      for a in ax do
        unless [``propext,``Classical.choice,``Quot.sound].contains a do
          throwError "unexpected dependency {a} in {name} at {key}"
      n := n + 1
    total := total + n
    IO.println s!"MODULE {name} {n}"
  IO.println s!"AUDITED {targets.length} modules {total} constants"