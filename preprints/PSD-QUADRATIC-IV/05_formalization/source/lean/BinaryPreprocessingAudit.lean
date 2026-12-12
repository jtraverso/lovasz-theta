import BinaryListSchedule

/-! Supplemental audit: actual binary machines for canonical blocks and
leaf schedules. These roots are separate from the frozen original audit.
-/

#check UnifiedPSD.BinaryGraphMask.run_computes
#print axioms UnifiedPSD.BinaryGraphMask.run_computes
#check UnifiedPSD.BinaryGraphMask.run_graph
#print axioms UnifiedPSD.BinaryGraphMask.run_graph
#check UnifiedPSD.BinaryBlockInseparability.inseparable_computes
#print axioms UnifiedPSD.BinaryBlockInseparability.inseparable_computes
#check UnifiedPSD.BinaryBlockInseparability.inseparable_input
#print axioms UnifiedPSD.BinaryBlockInseparability.inseparable_input
#check UnifiedPSD.BinaryBlockEnumeration.flat_computes
#print axioms UnifiedPSD.BinaryBlockEnumeration.flat_computes
#check UnifiedPSD.BinaryBlockEnumeration.flat_input
#print axioms UnifiedPSD.BinaryBlockEnumeration.flat_input
#check UnifiedPSD.BinaryBlockEnumeration.candidate_family
#print axioms UnifiedPSD.BinaryBlockEnumeration.candidate_family
#check UnifiedPSD.ListBlockSchedule.run_correct
#print axioms UnifiedPSD.ListBlockSchedule.run_correct
#check UnifiedPSD.BinaryListSchedule.runGraph_computes
#print axioms UnifiedPSD.BinaryListSchedule.runGraph_computes
#check UnifiedPSD.BinaryListSchedule.runGraph_correct
#print axioms UnifiedPSD.BinaryListSchedule.runGraph_correct
