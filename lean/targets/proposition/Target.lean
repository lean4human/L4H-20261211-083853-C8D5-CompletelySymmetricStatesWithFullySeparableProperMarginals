import Mathlib

open scoped BigOperators ComplexOrder

def wishpool_target_prop : Prop :=
  ∀ (N d : ℕ), 1 ≤ N → 3 ≤ d →
    ∀ ρ : Matrix (Fin d → Fin N) (Fin d → Fin N) ℂ,
      let fullySeparable :=
        fun (ι : Type) [Fintype ι] (σ : Matrix (ι → Fin N) (ι → Fin N) ℂ) =>
          ∃ (m : ℕ) (p : Fin m → ℝ) (v : Fin m → ι → Fin N → ℂ),
            (∀ s, 0 < p s) ∧ (∑ s, p s) = 1 ∧
            (∀ s k, (∑ j, Complex.normSq (v s k j)) = 1) ∧
            ∀ u w, σ u w = ∑ s, (p s : ℂ) *
              ((∏ k, v s k (u k)) * star (∏ k, v s k (w k)))
      let completelySymmetric : Prop :=
        ∀ (π : Equiv.Perm (Fin d ⊕ Fin d)) (i j : Fin d → Fin N),
          ρ (fun k => Sum.elim i j (π (Sum.inl k)))
            (fun k => Sum.elim i j (π (Sum.inr k))) = ρ i j
      ρ.PosSemidef → Matrix.trace ρ = 1 → completelySymmetric →
        (∀ K : Finset (Fin d), K.Nonempty → K ≠ Finset.univ →
          let word :=
            fun (u : {k : Fin d // k ∉ K} → Fin N)
                (t : {k : Fin d // k ∈ K} → Fin N) (k : Fin d) =>
              if hk : k ∈ K then t ⟨k, hk⟩ else u ⟨k, hk⟩
          let marginal :
              Matrix ({k : Fin d // k ∉ K} → Fin N)
                ({k : Fin d // k ∉ K} → Fin N) ℂ :=
            fun u w => ∑ t : ({k : Fin d // k ∈ K} → Fin N), ρ (word u t) (word w t)
          fullySeparable {k : Fin d // k ∉ K} marginal) →
        fullySeparable (Fin d) ρ
