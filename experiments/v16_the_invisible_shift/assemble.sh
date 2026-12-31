set -e
cat Rigid.lean A.lean B.lean Joint.lean Bridge.lean Selected.lean Residue.lean Portions.lean Scalar.lean | sed '/^import /d' > Tail.tmp
echo '/- ThetaJoint. Tested against LANA 684d7466511692c69f7c5fe4e5a206d55c694320. Older headers credit source snapshots. -/' > ThetaJoint.lean
cat ClockTheta.lean Tail.tmp >> ThetaJoint.lean
