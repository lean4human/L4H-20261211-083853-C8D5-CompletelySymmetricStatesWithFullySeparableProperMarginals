import Mathlib

open scoped BigOperators

namespace CompletelySymmetricMarginals

abbrev Qutrit := Fin 3
abbrev State := Matrix (Fin 3 → Qutrit) (Fin 3 → Qutrit) ℂ

abbrev Separable {ι : Type*} [Fintype ι] (σ : Matrix (ι → Qutrit) (ι → Qutrit) ℂ) : Prop :=
  ∃ (m : ℕ) (p : Fin m → ℝ) (v : Fin m → ι → Qutrit → ℂ),
    (∀ s, 0 < p s) ∧ (∑ s, p s) = 1 ∧
    (∀ s k, (∑ j, Complex.normSq (v s k j)) = 1) ∧
    ∀ u w, σ u w = ∑ s, (p s : ℂ) *
      ((∏ k, v s k (u k)) * star (∏ k, v s k (w k)))

def splitWord (K : Finset (Fin 3))
    (u : {k : Fin 3 // k ∉ K} → Qutrit) (t : {k : Fin 3 // k ∈ K} → Qutrit) (k : Fin 3) :
    Qutrit := if hk : k ∈ K then t ⟨k, hk⟩ else u ⟨k, hk⟩

def marginal (ρ : State) (K : Finset (Fin 3)) :
    Matrix ({k : Fin 3 // k ∉ K} → Qutrit) ({k : Fin 3 // k ∉ K} → Qutrit) ℂ :=
  fun u w => ∑ t : ({k : Fin 3 // k ∈ K} → Qutrit), ρ (splitWord K u t) (splitWord K w t)

def packed {m r : ℕ} (h : m+r=3) : (Fin m ⊕ Fin r) ≃ Fin 3 :=
  finSumFinEquiv.trans (finCongr h)

def appendWord {m r : ℕ} (h : m+r=3) (u : Fin m → Qutrit) (t : Fin r → Qutrit) :
    Fin 3 → Qutrit := Sum.elim u t ∘ (packed h).symm

def packedMarginal (ρ : State) {m r : ℕ} (h : m+r=3) : Matrix (Fin m → Qutrit) (Fin m → Qutrit) ℂ :=
  fun u w => ∑ t : Fin r → Qutrit, ρ (appendWord h u t) (appendWord h w t)

theorem separable_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {M : Matrix (κ → Qutrit) (κ → Qutrit) ℂ} (hM : Separable M) :
    Separable (fun u w => M (u ∘ e.symm) (w ∘ e.symm)) := by
  obtain ⟨n,p,v,hp,hpsum,hv,hvM⟩ := hM
  refine ⟨n,p,fun s i => v s (e i),hp,hpsum,fun s i => hv s (e i),?_⟩
  intro u w
  change M (u ∘ e.symm) (w ∘ e.symm) = _
  rw [hvM]
  apply Finset.sum_congr rfl
  intro s _
  have reindexProd (x : ι → Qutrit) :
      (∏ k : κ, v s k (x (e.symm k))) = ∏ k : ι, v s (e k) (x k) :=
    Fintype.prod_equiv e.symm _ _ (fun k => by simp)
  simp only [Function.comp_apply, reindexProd u, reindexProd w]

theorem marginal_reindexed (ρ : State)
    (hSymm : ∀ (π : Equiv.Perm (Fin 3)) i j, ρ (i ∘ π) (j ∘ π) = ρ i j)
    (K : Finset (Fin 3)) {m r : ℕ} (h : m+r=3)
    (e : {k : Fin 3 // k ∉ K} ≃ Fin m)
    (f : {k : Fin 3 // k ∈ K} ≃ Fin r)
    (u w : {k : Fin 3 // k ∉ K} → Qutrit) :
    marginal ρ K u w = packedMarginal ρ h (u ∘ e.symm) (w ∘ e.symm) := by
  classical
  let j : ({k : Fin 3 // k ∉ K} ⊕ {k : Fin 3 // k ∈ K}) ≃ Fin 3 :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl (fun k : Fin 3 => k ∈ K))
  let π : Equiv.Perm (Fin 3) :=
    (packed h).symm.trans ((Equiv.sumCongr e.symm f.symm).trans j)
  have wordEq (z : {k : Fin 3 // k ∉ K} → Qutrit)
      (t : {k : Fin 3 // k ∈ K} → Qutrit) :
      splitWord K z t ∘ π = appendWord h (z ∘ e.symm) (t ∘ f.symm) := by
    funext k
    obtain ⟨k,rfl⟩ := (packed h).surjective k
    cases k with
    | inl i => simp [Function.comp_apply, π, j, splitWord, appendWord, (e.symm i).property]
    | inr i => simp [Function.comp_apply, π, j, splitWord, appendWord, (f.symm i).property]
  unfold marginal packedMarginal
  refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => Qutrit) f) _ _ ?_
  intro t
  change ρ (splitWord K u t) (splitWord K w t) =
    ρ (appendWord h (u ∘ e.symm) (t ∘ f.symm)) (appendWord h (w ∘ e.symm) (t ∘ f.symm))
  rw [← wordEq, ← wordEq, hSymm]

end CompletelySymmetricMarginals
