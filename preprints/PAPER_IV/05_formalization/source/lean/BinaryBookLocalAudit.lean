import PaperIVEndpointAuditTools
import BinaryBookSelection
import BinaryBookOutput
import BinaryRationalDenominator
import BinaryBookHubs

/-! Exact binary implementations of the local book and denominator operations.
The matrix endpoint computes rational squares; its real PSD witness is confined
to the theorem of correctness. These are new continuation endpoints. -/

audit_endpoint UnifiedPSD.BinaryBookSelection.run_computes
audit_endpoint UnifiedPSD.BinaryBookSelection.run_correct
audit_endpoint UnifiedPSD.BinaryBookMatrix.run_computes
audit_endpoint UnifiedPSD.BinaryBookOutput.run_correct
audit_endpoint UnifiedPSD.BinaryRationalDenominator.run_computes
audit_endpoint UnifiedPSD.BinaryRationalDenominator.run_input
audit_endpoint UnifiedPSD.BinaryBookHubs.run_computes
audit_endpoint UnifiedPSD.BinaryBookHubs.chosen_correct
