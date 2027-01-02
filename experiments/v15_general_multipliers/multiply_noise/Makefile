.DEFAULT_GOAL := all
export LEAN_PATH := .
LEAN ?= lean
SOURCES := $(wildcard *.lean families/*.lean)
.PHONY: all clean
all: Audit.olean
%.olean: %.lean
	$(LEAN) -s 131072 -o $@ $<
clean:
	rm -f $(SOURCES:.lean=.olean)
Align.olean : Lower.olean
Allocate.olean : Reachability.olean Orbit.olean
Assign.olean : Index.olean Blueprint.olean
BlockAPI.olean : Interface.olean
Blocks.olean : BlockAPI.olean
Blueprint.olean : Rare.olean
Budget.olean : Layer.olean Splice.olean
Connect.olean : Merge.olean
Cuts.olean : Align.olean
EdgeCuts.olean : Packing.olean
Exists.olean : Prefix.olean
Fast.olean : Instance.olean
Finite.olean : Lower.olean
GridBuild.olean : Merge.olean
Index.olean : Allocate.olean
Instance.olean : Mask.olean
Interface.olean : Index.olean Blueprint.olean
Interface2.olean : Interface.olean
Join.olean : Blocks.olean Layers.olean Reserve.olean GridBuild.olean Connect.olean
Layer.olean : Reachability.olean
Layers.olean : Assign.olean Interface2.olean
Lift.olean : Budget.olean
Lower.olean : Impossible.olean
Mask.olean : EdgeCuts.olean
Merge.olean : Splice.olean BlockAPI.olean Interface2.olean
Optimal.olean : Exists.olean Join.olean Through.olean
Orbit.olean : Trail.olean Prefix.olean
Packing.olean : Trail.olean
Plan.olean : Standard.olean Instance.olean
Prefix.olean : Structural.olean
Rare.olean : Layer.olean
Reachability.olean : Plan.olean Exists.olean
Reduction.olean : Cuts.olean
Reserve.olean : Merge.olean
Ring.olean : Weighted.olean
Splice.olean : Plan.olean Fast.olean
Standard.olean : Mask.olean Ring.olean
Structural.olean : Tiles.olean
Three.olean : Finite.olean
Through.olean : families/C11_9.olean families/C11_7.olean families/C10_7.olean families/C9_7.olean families/C11_10.olean families/C8_5.olean families/C10_9.olean families/C7_5.olean families/C11_8.olean families/C9_8.olean families/C11_6.olean families/C8_7.olean families/C11_5.olean families/C9_5.olean families/C11_4.olean families/C7_6.olean families/C9_4.olean families/C11_3.olean families/C10_3.olean families/C6_5.olean families/C7_4.olean families/C8_3.olean families/C11_2.olean families/C7_3.olean families/C5_4.olean families/C9_2.olean families/C5_3.olean families/C7_2.olean families/C4_3.olean families/C5_2.olean Three.olean
Tiles.olean : Reduction.olean
Trail.olean : Euler.olean Structural.olean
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
Lengths.olean : Optimal.olean
Examples.olean : Lengths.olean
One.olean : Optimal.olean
Classification.olean : One.olean Lengths.olean
Audit.olean : Classification.olean Examples.olean
