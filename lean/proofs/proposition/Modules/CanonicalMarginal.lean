import SplitMarginal

open scoped Matrix

namespace CompletelySymmetricMarginals

def lastMarginal (ρ : State) : Matrix (Fin 2 → Qutrit) (Fin 2 → Qutrit) ℂ :=
  fun u w => ∑ t : Qutrit, ρ ![u 0,u 1,t] ![w 0,w 1,t]

theorem packed_two_eq_last (ρ : State) : packedMarginal ρ (r := 1) (m := 2) (by decide) =
    lastMarginal ρ := by
  ext u w
  unfold packedMarginal lastMarginal
  let e : (Fin 1 → Qutrit) ≃ Qutrit := (Equiv.funUnique (Fin 1) Qutrit)
  refine Fintype.sum_equiv e _ _ ?_
  intro t
  have he (u : Fin 2 → Qutrit) :
      appendWord (m := 2) (r := 1) (by decide) u t = ![u 0, u 1, e t] := by
    funext k
    fin_cases k <;> rfl
  rw [he, he]

theorem one_marginal_of_last (ρ : State) (hρ : Separable (lastMarginal ρ)) :
    Separable (packedMarginal ρ (r := 2) (m := 1) (by decide)) := by
  classical
  obtain ⟨m,p,v,hp,hpsum,hnorm,hsep⟩ := hρ
  refine ⟨m,p,fun j _ => v j 0,hp,hpsum,fun j _ => hnorm j 0,?_⟩
  intro u w
  have hAppend (z : Fin 1 → Qutrit) (t : Fin 2 → Qutrit) :
      appendWord (m := 1) (r := 2) (by decide) z t = ![z 0,t 0,t 1] := by
    funext k
    fin_cases k <;> rfl
  unfold packedMarginal
  simp only [hAppend, Fin.prod_univ_one]
  let e : (Fin 2 → Qutrit) ≃ Qutrit × Qutrit :=
    { toFun := fun x => (x 0,x 1)
      invFun := fun x => ![x.1,x.2]
      left_inv := by intro x; funext j; fin_cases j <;> rfl
      right_inv := by rintro ⟨x,y⟩; rfl }
  have he :
      (∑ t : Fin 2 → Qutrit, ρ ![u 0,t 0,t 1] ![w 0,t 0,t 1]) =
      ∑ s : Qutrit, lastMarginal ρ ![u 0,s] ![w 0,s] := by
    calc
      _ = ∑ q : Qutrit × Qutrit, ρ ![u 0,q.1,q.2] ![w 0,q.1,q.2] :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by rw [Fintype.sum_prod_type]; rfl
  rw [he]
  have hs (s : Qutrit) := hsep ![u 0,s] ![w 0,s]
  simp_rw [hs, Fin.prod_univ_two, star_mul']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hnormC : ∑ s : Qutrit, v j 1 s * star (v j 1 s) = (1 : ℂ) := by
    simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, hnorm j 1, Complex.ofReal_one]
  calc
    _ = ∑ s : Qutrit, ((p j : ℂ) * (v j 0 (u 0) * star (v j 0 (w 0)))) *
            (v j 1 s * star (v j 1 s)) := by
          apply Finset.sum_congr rfl
          intro s _
          ring
    _ = _ := by rw [← Finset.mul_sum, hnormC, mul_one]

end CompletelySymmetricMarginals
