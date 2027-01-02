.DEFAULT_GOAL := all
export LEAN_PATH := .
LEAN ?= lean
SOURCES := $(wildcard *.lean families/*.lean)
.PHONY: all clean original general wide exact mersenne binary3
all: original wide exact
original: Audit.olean
wide: WideAudit.olean
exact: FinalAudit.olean
binary3: BinaryResult.olean All19.olean Collision.olean
mersenne: MersenneLower.olean
general: Universal.olean Boundary.olean
%.olean: %.lean
	$(LEAN) -s 131072 -o $@ $<
clean:
	rm -f $(SOURCES:.lean=.olean)
Align.olean : Lower.olean
All19.olean : Cover19.olean Extra.olean
Allocate.olean : Reachability.olean Orbit.olean
Assign.olean : Index.olean Blueprint.olean
Audit.olean : Examples.olean Classification.olean
BinaryResult.olean : Seed3.olean Seed2.olean No18.olean Nineteen.olean
BinaryTables.olean : Exists.olean
BlockAPI.olean : Interface.olean
BlockUpper.olean : Grouping.olean WideLower.olean Optimal.olean
Blocks.olean : BlockAPI.olean
Blueprint.olean : Rare.olean
Boundary.olean : Paths.olean MersenneLower.olean Return.olean ForcedInput.olean
Budget.olean : Layer.olean Splice.olean
Classification.olean : One.olean Lengths.olean
Collision.olean : No18.olean
Combined.olean : ProbeSharp.olean Universal.olean Boundary.olean Nineteen.olean Seventh.olean
Connect.olean : Merge.olean
Cover19.olean : No18.olean Winners.olean
Cuts.olean : Align.olean
Demo.olean : Universal.olean
Departure.olean : LoopRivals.olean
EdgeCuts.olean : Packing.olean
Encoding.olean : Exists.olean
Examples.olean : Lengths.olean
Exists.olean : Prefix.olean
Extra.olean : No18.olean
Fast.olean : Instance.olean
FastCheck.olean : GridCheck.olean
FinalAudit.olean : Combined.olean
Finite.olean : Lower.olean
Forced.olean : WideReach.olean FrontSharp.olean
ForcedInput.olean : Forced.olean Majority.olean Index.olean
FrontSharp.olean : WideFront.olean
GridBuild.olean : Merge.olean
GridCheck.olean : Split.olean
Grouping.olean : Encoding.olean
Growth.olean : BinaryTables.olean Period3.olean
Index.olean : Allocate.olean
Instance.olean : Mask.olean
Interface.olean : Index.olean Blueprint.olean
Interface2.olean : Interface.olean
IsoCheck.olean : WideReach.olean
Join.olean : Blocks.olean Layers.olean Reserve.olean GridBuild.olean Connect.olean
Layer.olean : Reachability.olean
Layers.olean : Assign.olean Interface2.olean
Lengths.olean : Optimal.olean
Lift.olean : Budget.olean
LoopRivals.olean : WideLower.olean
LoopTail.olean : LoopRivals.olean
Lower.olean : Impossible.olean
Majority.olean : WideLower.olean
Mask.olean : EdgeCuts.olean
Merge.olean : Splice.olean BlockAPI.olean Interface2.olean
Mersenne.olean : Forced.olean WideLower.olean
MersenneLower.olean : Mersenne.olean LoopTail.olean Departure.olean
Minimum.olean : Paths.olean BlockUpper.olean WideExistence.olean
Nineteen.olean : BinaryTables.olean
No18.olean : WideLower.olean
One.olean : Optimal.olean
Optimal.olean : Exists.olean Join.olean Through.olean
Orbit.olean : Trail.olean Prefix.olean
Packing.olean : Trail.olean
Paths.olean : Forced.olean Split.olean
Period3.olean : Exists.olean
Plan.olean : Standard.olean Instance.olean
Prefix.olean : Structural.olean
ProbeSharp.olean : SmallProbe.olean
Rare.olean : Layer.olean
Reachability.olean : Plan.olean Exists.olean
Reduction.olean : Cuts.olean
Reserve.olean : Merge.olean
Results.olean : case271.olean case251.olean case341.olean FastCheck.olean MersenneLower.olean Minimum.olean
Return.olean : Forced.olean
Ring.olean : Weighted.olean
Seed2.olean : Growth.olean
Seed3.olean : Growth.olean
Seventh.olean : case272.olean Results.olean
SmallProbe.olean : IsoCheck.olean Encoding.olean
Splice.olean : Plan.olean Fast.olean
Split.olean : IsoCheck.olean Majority.olean
Standard.olean : Mask.olean Ring.olean
Structural.olean : Tiles.olean
Three.olean : Finite.olean
Through.olean : families/C11_9.olean families/C11_7.olean families/C10_7.olean families/C9_7.olean families/C11_10.olean families/C8_5.olean families/C10_9.olean families/C7_5.olean families/C11_8.olean families/C9_8.olean families/C11_6.olean families/C8_7.olean families/C11_5.olean families/C9_5.olean families/C11_4.olean families/C7_6.olean families/C9_4.olean families/C11_3.olean families/C10_3.olean families/C6_5.olean families/C7_4.olean families/C8_3.olean families/C11_2.olean families/C7_3.olean families/C5_4.olean families/C9_2.olean families/C5_3.olean families/C7_2.olean families/C4_3.olean families/C5_2.olean Three.olean
Tiles.olean : Reduction.olean
Trail.olean : Euler.olean Structural.olean
Universal.olean : MersenneLower.olean Minimum.olean Return.olean ForcedInput.olean Classification.olean
WideAudit.olean : FrontSharp.olean BinaryResult.olean BlockUpper.olean WideExistence.olean All19.olean Collision.olean
WideExistence.olean : WideFront.olean WideLower.olean
WideFront.olean : Exists.olean
WideLower.olean : WideReach.olean
WideReach.olean : Exists.olean
Winners.olean : BinaryTables.olean
case251.olean : GridCheck.olean
case271.olean : GridCheck.olean
case272.olean : GridCheck.olean
case341.olean : GridCheck.olean
families/C10_3.olean : Lift.olean
families/C10_7.olean : Lift.olean
families/C10_9.olean : Lift.olean
families/C11_10.olean : Lift.olean
families/C11_2.olean : Lift.olean
families/C11_3.olean : Lift.olean
families/C11_4.olean : Lift.olean
families/C11_5.olean : Lift.olean
families/C11_6.olean : Lift.olean
families/C11_7.olean : Lift.olean
families/C11_8.olean : Lift.olean
families/C11_9.olean : Lift.olean
families/C4_3.olean : Lift.olean
families/C5_2.olean : Lift.olean
families/C5_3.olean : Lift.olean
families/C5_4.olean : Lift.olean
families/C6_5.olean : Lift.olean
families/C7_2.olean : Lift.olean
families/C7_3.olean : Lift.olean
families/C7_4.olean : Lift.olean
families/C7_5.olean : Lift.olean
families/C7_6.olean : Lift.olean
families/C8_3.olean : Lift.olean
families/C8_5.olean : Lift.olean
families/C8_7.olean : Lift.olean
families/C9_2.olean : Lift.olean
families/C9_4.olean : Lift.olean
families/C9_5.olean : Lift.olean
families/C9_7.olean : Lift.olean
families/C9_8.olean : Lift.olean
