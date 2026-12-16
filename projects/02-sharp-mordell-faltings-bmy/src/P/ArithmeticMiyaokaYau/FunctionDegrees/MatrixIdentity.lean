import P.ArithmeticMiyaokaYau.FunctionDegrees.GenusLePow

noncomputable section
namespace Arithmetic.EffectiveFormImpl.LeDefFinrankSupAddFinrankInfEqTheory
open FunctionFieldCurves IntermediateField MaxDefFrameTheory OfCompSumPreimageTheory
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (L : CardInjectiveSupportMonomialPrimes)

omit [IrreducibleSubmoduleCondition k K] in
theorem mLeAdd (A B : EqnLocallyOpensToBaseData k K) : (A + B).asIdealEqP = A.asIdealEqP + B.asIdealEqP := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

omit [IrreducibleSubmoduleCondition k K] in
theorem finrankBound_134 {S T : Submodule k K} [FiniteDimensional k T] (h : S ≤ T) :
    Module.finrank k S ≤ Module.finrank k T :=
  LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

include L

theorem matrixIdentity_3 {x y : K} (hP : ArithmeticEffectiveFormCondition_2) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : toNatInProof k y ≤ n) (f : K) (D : ℕ) (hD : toNatInProof k f + (n + 1) ^ 2 ≤ D) :
    ∃ c c' : Fin (D + 1) × Fin (Module.finrank k⟮x⟯ K) → k,
      (∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≠ 0 ∧
      f = (∑ p, c p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
        ∑ p, c' p • (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  set N := Module.finrank k⟮x⟯ K with hXIdentity_2
  have hN1 : 0 < N := by omega
  let v : Fin (D + 1) × Fin N → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  by_cases hf : f = 0
  · refine ⟨0, fun p => if p = (0, ⟨0, hN1⟩) then 1 else 0, ?_, ?_⟩
    · simp
    · simp [hf]
  obtain ⟨matrixInProof_7, hMatrixIdentity_61, hMatrixToNat, hxE⟩ := (hPl.le x (toNatInProof k x)).mp le_rfl
  obtain ⟨MoreCondition, hMoreConditionToNat_2, hMoreConditionToNat, isAlgebraicInProof_148⟩ := (hPl.le y (toNatInProof k y)).mp le_rfl
  obtain ⟨SubringUnivCondition, hPolynomialDistinct_9, hToRingHom_2, hfE⟩ := (hPl.le f (toNatInProof k f)).mp le_rfl
  have hDegreeNonnegIdentity_5 := degreeNonneg matrixInProof_7 hMatrixIdentity_61
  have hDegreeNonnegIdentity_2 := degreeNonneg MoreCondition hMoreConditionToNat_2
  have hDegreeNonnegIdentity_6 := degreeNonneg SubringUnivCondition hPolynomialDistinct_9
  let E : EqnLocallyOpensToBaseData k K := (D : ℤ) • matrixInProof_7 + ((N : ℤ) - 1) • MoreCondition + SubringUnivCondition
  have hSupportIdentity_2 : E.asIdealEqP = (D : ℤ) * matrixInProof_7.asIdealEqP + ((N : ℤ) - 1) * MoreCondition.asIdealEqP + SubringUnivCondition.asIdealEqP := by
    simp only [E]; rw [mLeAdd, addIdentity_355]
  have numInProof_6 : ∀ P, E P = (D : ℤ) * matrixInProof_7 P + ((N : ℤ) - 1) * MoreCondition P + SubringUnivCondition P := by
    intro P; simp [E]
  have a3 : ∀ P, 0 ≤ SubringUnivCondition P := fun P => by simpa using Finsupp.le_def.mp hPolynomialDistinct_9 P
  have mono : ∀ (p : Fin (D + 1) × Fin N) (P : PlaceImpl k K),
      P.oneLeFinrank (-((D : ℤ) * matrixInProof_7 P + ((N : ℤ) - 1) * MoreCondition P)) (v p) := by
    intro p P
    have hx := (L.placeCondition k K matrixInProof_7 x).mp hxE P
    have hy' := (L.placeCondition k K MoreCondition y).mp isAlgebraicInProof_148 P
    have h1 := algebraMapInProof_3 L (succPowSucc_2 L hx p.1) (succPowSucc_2 L hy' p.2)
    apply leTransInProof L h1
    have a1 : 0 ≤ matrixInProof_7 P := by simpa using Finsupp.le_def.mp hMatrixIdentity_61 P
    have a2 : 0 ≤ MoreCondition P := by simpa using Finsupp.le_def.mp hMoreConditionToNat_2 P
    have b1Impl : ((p.1 : ℕ) : ℤ) ≤ D := by have := p.1.2; omega
    have b2Impl : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    nlinarith
  let V := Submodule.span k (Set.range v)
  have hzInProof : V ≤ pImpl k E := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, L.placeCondition k K]
    intro P
    exact leTransInProof L (mono p P) (by rw [numInProof_6]; linarith [a3 P])
  let W := V.map (LinearMap.mulLeft k f)
  have withTopInProof_5 : W ≤ pImpl k E := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, L.placeCondition k K]
    intro P
    have := algebraMapInProof_3 L ((L.placeCondition k K SubringUnivCondition f).mp hfE P) (mono p P)
    exact leTransInProof L this (by rw [numInProof_6]; linarith)
  haveI := L.ratFunc_5 k K E
  have hli : LinearIndependent k v := (linearIndependentGtPow_6 L hxc htop).comp
    (fun p : Fin (D + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  have hV : Module.finrank k V = (D + 1) * N := by
    rw [finrank_span_eq_card hli]; simp
  haveI : FiniteDimensional k V := Submodule.finiteDimensional_of_le hzInProof
  have hW : Module.finrank k W = (D + 1) * N := by
    rw [← hV]
    exact (LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (mul_right_injective₀ hf) V)).symm
  haveI : FiniteDimensional k W := Submodule.finiteDimensional_of_le withTopInProof_5
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup : Module.finrank k ↥(V ⊔ W) ≤ Module.finrank k (pImpl k E) :=
    finrankBound_134 (sup_le hzInProof withTopInProof_5)
  have hE0 : 0 ≤ E.asIdealEqP := by
    rw [hSupportIdentity_2]
    have : (0 : ℤ) ≤ (N : ℤ) - 1 := by omega
    positivity
  have hdim := L.finrankCondition k K E hE0
  have hinf : V ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    rw [hSupportIdentity_2] at hdim
    have c1 : matrixInProof_7.asIdealEqP ≤ N := by omega
    have c2 : MoreCondition.asIdealEqP ≤ n := by omega
    have c3Impl : (N : ℤ) ≤ n := by exact_mod_cast hN
    have ofNatCond : SubringUnivCondition.asIdealEqP + ((n : ℤ) + 1) ^ 2 ≤ D := by
      have : (toNatInProof k f : ℤ) + ((n : ℤ) + 1) ^ 2 ≤ D := by exact_mod_cast hD
      linarith
    have ofNatCond_2 : (((D + 1) * N : ℕ) : ℤ) + ((D + 1) * N : ℕ) ≤ Module.finrank k (pImpl k E) := by
      have := hsup; omega
    push_cast at ofNatCond_2
    nlinarith
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hwV, hWBound⟩ := Submodule.mem_inf.mp hw
  obtain ⟨u, hu, hfu⟩ := Submodule.mem_map.mp hWBound
  rw [LinearMap.mulLeft_apply] at hfu
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hfu; exact hw0 hfu.symm
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hwV
  refine ⟨c, c', ?_, ?_⟩
  · show ∑ p, c' p • v p ≠ 0
    rw [hc']; exact hu0
  · show f = (∑ p, c p • v p) / ∑ p, c' p • v p
    rw [hc, hc', ← hfu, mul_div_cancel_right₀ f hu0]

end Arithmetic.EffectiveFormImpl.LeDefFinrankSupAddFinrankInfEqTheory
