-- InductiveFourier: clean separation of Domain, Tests, and Proofs.

-- 1. Pure functional Domain (zero proof code)
import InductiveFourier.Domain.Binary
import InductiveFourier.Domain.Signal
import InductiveFourier.Domain.Numeric
import InductiveFourier.Domain.Fourier

-- 2. Unit Tests
import InductiveFourier.Tests.BinaryTests
import InductiveFourier.Tests.NumericTests

-- 3. Formal Proofs (separated from Domain)
import InductiveFourier.Proofs.Binary
import InductiveFourier.Proofs.Angles
import InductiveFourier.Proofs.FourierBase
import InductiveFourier.Proofs.Butterfly
import InductiveFourier.Proofs.FFT
import InductiveFourier.Proofs.RealFreq
import InductiveFourier.Proofs.Dsinc
import InductiveFourier.Proofs.Orthogonality
import InductiveFourier.Proofs.DifTurns
