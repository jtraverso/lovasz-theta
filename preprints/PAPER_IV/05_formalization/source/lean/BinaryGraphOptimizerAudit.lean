import BinaryGraphOptimizer
import PaperIVEndpointAuditTools

/-! The final binary optimizer has no external numerical oracle, schedule,
denominator bound or real matrix in its input. -/

audit_endpoint UnifiedPSD.BinaryGraphOptimizer.run_computes
audit_endpoint UnifiedPSD.BinaryGraphOptimizer.run_tm2
audit_endpoint UnifiedPSD.BinaryGraphOptimizer.run_correct
audit_endpoint UnifiedPSD.BinaryGraphOptimizer.recognize_correct
audit_endpoint UnifiedPSD.BinaryGraphOptimizer.checked_computes
audit_endpoint UnifiedPSD.BinaryGraphOptimizer.checked_correct
