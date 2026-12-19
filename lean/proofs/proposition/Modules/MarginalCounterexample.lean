import ProperMarginals
import TwoQutritMarginal
import D5.S3.Quantum.Entanglement.Witness.ThreeQutritCompletelySymmetricEntangled

open Matrix
open scoped ComplexOrder

namespace CompletelySymmetricMarginals

open private state state_cs state_psd state_trace state_entangled from
  D5.S3.Quantum.Entanglement.Witness.ThreeQutritCompletelySymmetricEntangled

theorem originalState_entangled : ¬ Separable state := by
  intro h
  apply state_entangled
  obtain ⟨n,p,v,hp,hs,hv,he⟩ := h
  refine ⟨n,p,v,hp,hs,hv,?_⟩
  ext u w
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    Pi.star_apply, MultilinearMap.piFamily_apply, MultilinearMap.mkPiAlgebra_apply] using he u w

theorem originalState_proper_marginal
    (hLast : Separable (lastMarginal state)) (K : Finset (Fin 3))
    (h0 : K.Nonempty) (h3 : K ≠ Finset.univ) :
    Separable (marginal state K) := by
  apply proper_marginal_separable state _ hLast K h0 h3
  intro π i j
  exact state_cs (Equiv.sumCongr π π) i j

theorem originalState_physical :
    state.PosSemidef ∧ state.trace = 1 ∧
    D5.S3.Quantum.Entanglement.Witness.ThreeQutritCompletelySymmetricEntangled.IsCompletelySymmetric state :=
  ⟨state_psd,state_trace,state_cs⟩

end CompletelySymmetricMarginals
