-- trureturing-ref: 15bf71f93a0058651143c8fba8900e492c98cdc0
import Target
import MarginalCounterexample

open CompletelySymmetricMarginals

open private state from
  D5.S3.Quantum.Entanglement.Witness.ThreeQutritCompletelySymmetricEntangled

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hm : Separable (lastMarginal state) := TwoQutritMarginal.canonicalMarginal_witness
  exact originalState_entangled
    (h 3 3 (by decide) (by decide) state originalState_physical.1
      originalState_physical.2.1 originalState_physical.2.2
      (fun K h0 h3 => originalState_proper_marginal hm K h0 h3))
