import BinaryResidualIteration
import PaperIVEndpointAuditTools

/-! Kernel audit of the complete binary path-search machines. -/

audit_endpoint UnifiedPSD.BinaryResidualTable.run_computes
audit_endpoint UnifiedPSD.BinaryResidualTable.run_pack
audit_endpoint UnifiedPSD.BinaryResidualIteration.run_computes
audit_endpoint UnifiedPSD.BinaryResidualIteration.run_input
