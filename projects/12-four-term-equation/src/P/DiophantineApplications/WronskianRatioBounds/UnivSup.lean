import P.DiophantineApplications.WronskianRatioBounds.SubStrictBound

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)

theorem mulEqAdd_64 (c : Fin 4 → F) (k l m : Fin 4) :
    c m * coordinateWronskian D c k l = c k * coordinateWronskian D c m l + c l * coordinateWronskian D c k m := by
  simp only [coordinateWronskian]; ring

theorem valuationMapNegEq (c : Fin 4 → F) (k l : Fin 4) : v (coordinateWronskian D c k l) = v (coordinateWronskian D c l k) := by
  have : coordinateWronskian D c k l = -coordinateWronskian D c l k := by simp only [coordinateWronskian]; ring
  rw [this, Valuation.map_neg]

theorem powIdentity_185 [CharZero F] (c : Fin 4 → F) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * coordinateWronskian D c 2 3 = c 0 ^ 7 * coordinateWronskian D c 0 3 - c 1 ^ 7 * coordinateWronskian D c 1 3 := by
  have hD : D (c 0 ^ 8 + c 3 ^ 8) = D (c 1 ^ 8 + c 2 ^ 8) := by rw [e]
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have h8Impl : (8 : F) ≠ 0 := by exact_mod_cast (by norm_num : (8 : ℕ) ≠ 0)
  have h' : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    apply mul_left_cancel₀ h8Impl
    linear_combination hD
  simp only [coordinateWronskian]
  linear_combination -(D (c 3)) * e + c 3 * h'

def univSup_11 (c : Fin 4 → F) : Γ := Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)

theorem univSupBound (c : Fin 4 → F) (k l : Fin 4) : v (coordinateWronskian D c k l) ≤ univSup_11 D v c :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (k, l))

theorem univSupIdentity_3 (c : Fin 4 → F) : ∃ k l, v (coordinateWronskian D c k l) = univSup_11 D v c := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => v (coordinateWronskian D c q.1 q.2))
  exact ⟨q.1, q.2, hq.symm⟩

theorem univSupIdentity_5 (c : Fin 4 → F) : maxWronskianRatio D v c = univSup_11 D v c / maxCoordinateValuation v c ^ 2 := rfl

end
end Arithmetic.TwoAdicEighthPowers
