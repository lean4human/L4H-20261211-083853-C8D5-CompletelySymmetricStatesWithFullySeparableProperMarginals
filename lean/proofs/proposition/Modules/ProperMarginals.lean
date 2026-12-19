import CanonicalMarginal

namespace CompletelySymmetricMarginals

theorem proper_marginal_separable (ρ : State)
    (hSymm : ∀ (π : Equiv.Perm (Fin 3)) i j, ρ (i ∘ π) (j ∘ π) = ρ i j)
    (hLast : Separable (lastMarginal ρ)) (K : Finset (Fin 3))
    (hK0 : K.Nonempty) (hK3 : K ≠ Finset.univ) :
    Separable (marginal ρ K) := by
  classical
  have hPos : 0 < K.card := Finset.card_pos.mpr hK0
  have hLt : K.card < 3 := by
    simpa using Finset.card_lt_card (show K ⊂ Finset.univ from
      lt_of_le_of_ne (Finset.subset_univ K) hK3)
  have hTraced : Fintype.card {k : Fin 3 // k ∈ K} = K.card := Fintype.card_coe K
  have hKept : Fintype.card {k : Fin 3 // k ∉ K} = 3 - K.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hTraced]
  rcases (show K.card = 1 ∨ K.card = 2 by omega) with h | h
  · let e := Fintype.equivOfCardEq (show Fintype.card {k : Fin 3 // k ∉ K} = Fintype.card (Fin 2) by
      simp [hKept,h])
    let f := Fintype.equivOfCardEq (show Fintype.card {k : Fin 3 // k ∈ K} = Fintype.card (Fin 1) by
      simp [hTraced,h])
    have hp : Separable (packedMarginal ρ (m := 2) (r := 1) (by decide)) := by
      rw [packed_two_eq_last]
      exact hLast
    have he : marginal ρ K = (fun u w => packedMarginal ρ (m := 2) (r := 1) (by decide)
          (u ∘ e.symm) (w ∘ e.symm)) := by
      ext u w
      exact marginal_reindexed ρ hSymm K (by decide) e f u w
    exact he ▸ separable_reindex e hp
  · let e := Fintype.equivOfCardEq (show Fintype.card {k : Fin 3 // k ∉ K} = Fintype.card (Fin 1) by
      simp [hKept,h])
    let f := Fintype.equivOfCardEq (show Fintype.card {k : Fin 3 // k ∈ K} = Fintype.card (Fin 2) by
      simp [hTraced,h])
    have hp := one_marginal_of_last ρ hLast
    have he : marginal ρ K = (fun u w => packedMarginal ρ (m := 1) (r := 2) (by decide)
          (u ∘ e.symm) (w ∘ e.symm)) := by
      ext u w
      exact marginal_reindexed ρ hSymm K (by decide) e f u w
    exact he ▸ separable_reindex e hp

end CompletelySymmetricMarginals
