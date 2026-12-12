import BinaryPerfectParameters

/-! Supplemental audit of the actual binary implicit-constraint ellipsoid.
The final concrete matching assembly has a separate audit, so the
separator hypothesis in these generic interfaces remains explicit.
-/

#check UnifiedPSD.BinaryOracleEllipsoidStep.step_computes
#print axioms UnifiedPSD.BinaryOracleEllipsoidStep.step_computes
#check UnifiedPSD.BinaryOracleEllipsoidStep.iterate_pack
#print axioms UnifiedPSD.BinaryOracleEllipsoidStep.iterate_pack
#check UnifiedPSD.BinaryOracleEllipsoidIteration.run_computes
#print axioms UnifiedPSD.BinaryOracleEllipsoidIteration.run_computes
#check UnifiedPSD.BinaryOracleEllipsoidIteration.run_pack_of_budget
#print axioms UnifiedPSD.BinaryOracleEllipsoidIteration.run_pack_of_budget
#check UnifiedPSD.BinaryOracleWeakSolve.run_computes
#print axioms UnifiedPSD.BinaryOracleWeakSolve.run_computes
#check UnifiedPSD.BinaryOracleWeakSolve.run_matching
#print axioms UnifiedPSD.BinaryOracleWeakSolve.run_matching
#check UnifiedPSD.BinaryPairCoordinates.run_computes
#print axioms UnifiedPSD.BinaryPairCoordinates.run_computes
#check UnifiedPSD.BinaryPairCoordinates.run_ofFn
#print axioms UnifiedPSD.BinaryPairCoordinates.run_ofFn
#check UnifiedPSD.BinaryPerfectParameters.prepared_computes
#print axioms UnifiedPSD.BinaryPerfectParameters.prepared_computes
#check UnifiedPSD.BinaryPerfectParameters.prepared_input
#print axioms UnifiedPSD.BinaryPerfectParameters.prepared_input
#check UnifiedPSD.BinaryPerfectParameters.run_computes
#print axioms UnifiedPSD.BinaryPerfectParameters.run_computes
#check UnifiedPSD.BinaryPerfectParameters.run_input
#print axioms UnifiedPSD.BinaryPerfectParameters.run_input
