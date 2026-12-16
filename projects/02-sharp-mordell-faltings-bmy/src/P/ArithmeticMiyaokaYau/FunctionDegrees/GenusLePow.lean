import P.ArithmeticMiyaokaYau.FunctionDegrees.RankLeAdjoin
import P.ArithmeticMiyaokaYau.FunctionDegrees.ValuationIdentity

noncomputable section
namespace Arithmetic.EffectiveFormImpl.OfCompSumPreimageTheory
open FunctionFieldCurves IntermediateField MaxDefFrameTheory
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (L : CardInjectiveSupportMonomialPrimes)

omit [IrreducibleSubmoduleCondition k K] in
theorem addIdentity_355 (a b : ℤ) (D1 D2 : EqnLocallyOpensToBaseData k K) :
    EqnLocallyOpensToBaseData.asIdealEqP (a • D1 + b • D2) = a * D1.asIdealEqP + b * D2.asIdealEqP := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl)]
  simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum]

omit [IrreducibleSubmoduleCondition k K] in
theorem degreeNonneg (D : EqnLocallyOpensToBaseData k K) (h : 0 ≤ D) : 0 ≤ D.asIdealEqP :=
  Finset.sum_nonneg fun P _ => by simpa using Finsupp.le_def.mp h P

include L

theorem succPowSucc_2 {P : PlaceImpl k K} {a : ℤ} {f : K} (h : P.oneLeFinrank a f) (m : ℕ) :
    P.oneLeFinrank (m * a) (f ^ m) := by
  induction m with
  | zero => simpa using algebraMapInProof_4 L P 1
  | succ m ih =>
    rw [pow_succ]
    have := algebraMapInProof_3 L ih h
    push_cast
    convert this using 2; ring

theorem genusLePow {x y : K} (hP : ArithmeticEffectiveFormCondition_2) (hxc : ∀ c : k, x ≠ algebraMap k K c)
    (htop : adjoin k ({x, y} : Set K) = ⊤) (n : ℕ) (hN : Module.finrank k⟮x⟯ K ≤ n)
    (hy : toNatInProof k y ≤ n) : genusImpl k K ≤ n ^ 2 := by
  have hPl := hP k K
  obtain ⟨hrk, hpos⟩ := hPl.rank x hxc
  obtain ⟨matrixInProof_7, hMatrixIdentity_61, hMatrixToNat, hxE⟩ := (hPl.le x (toNatInProof k x)).mp le_rfl
  obtain ⟨MoreCondition, hMoreConditionToNat_2, hMoreConditionToNat, isAlgebraicInProof_148⟩ := (hPl.le y (toNatInProof k y)).mp le_rfl
  have hMatrixIdentity_139 : toNatInProof k x ≤ matrixInProof_7.asIdealEqP.toNat :=
    (hPl.le x _).mpr ⟨matrixInProof_7, hMatrixIdentity_61, Int.self_le_toNat _, hxE⟩
  set N := Module.finrank k⟮x⟯ K with hXIdentity_2
  set g := genusImpl k K with hg
  have hDegreeNonnegIdentity_4 : 0 ≤ MoreCondition.asIdealEqP := degreeNonneg MoreCondition hMoreConditionToNat_2
  let E : EqnLocallyOpensToBaseData k K := ((2 * g : ℕ) : ℤ) • matrixInProof_7 + ((N : ℤ) - 1) • MoreCondition
  have hSupportIdentity_2 : E.asIdealEqP = ((2 * g : ℕ) : ℤ) * matrixInProof_7.asIdealEqP + ((N : ℤ) - 1) * MoreCondition.asIdealEqP := addIdentity_355 _ _ _ _
  have numInProof_6 : ∀ P, E P = ((2 * g : ℕ) : ℤ) * matrixInProof_7 P + ((N : ℤ) - 1) * MoreCondition P := by
    intro P; simp [E]
  have hmem : ∀ p : Fin (2 * g + 1) × Fin N, x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ) ∈ pImpl k E := by
    intro p
    rw [L.placeCondition k K]
    intro P
    have hx := (L.placeCondition k K matrixInProof_7 x).mp hxE P
    have hy' := (L.placeCondition k K MoreCondition y).mp isAlgebraicInProof_148 P
    have h1 := algebraMapInProof_3 L (succPowSucc_2 L hx p.1) (succPowSucc_2 L hy' p.2)
    apply leTransInProof L h1
    have a1 : 0 ≤ matrixInProof_7 P := by simpa using Finsupp.le_def.mp hMatrixIdentity_61 P
    have a2 : 0 ≤ MoreCondition P := by simpa using Finsupp.le_def.mp hMoreConditionToNat_2 P
    have b1Impl : ((p.1 : ℕ) : ℤ) ≤ ((2 * g : ℕ) : ℤ) := by have := p.1.2; omega
    have b2Impl : ((p.2 : ℕ) : ℤ) ≤ (N : ℤ) - 1 := by have := p.2.2; omega
    rw [numInProof_6]
    nlinarith
  have hli := (linearIndependentGtPow_6 L hxc htop).comp (fun p : Fin (2 * g + 1) × Fin N => ((p.1 : ℕ), p.2))
    (by intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext (Fin.ext h.1) h.2)
  haveI := L.ratFunc_5 k K E
  have linearIndependentInProof_54 : LinearIndependent k (fun p : Fin (2 * g + 1) × Fin N =>
      (⟨x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ), hmem p⟩ : pImpl k E)) :=
    LinearIndependent.of_comp (pImpl k E).subtype hli
  have hcard := linearIndependentInProof_54.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have c0 : (N : ℤ) ≤ matrixInProof_7.asIdealEqP := by omega
  have ofNatCond : (1 : ℤ) ≤ N := by omega
  have hbig : 2 * (g : ℤ) - 2 < E.asIdealEqP := by
    rw [hSupportIdentity_2]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) g) (by linarith : (0 : ℤ) ≤ matrixInProof_7.asIdealEqP - 1),
      mul_nonneg (by linarith : (0 : ℤ) ≤ (N : ℤ) - 1) hDegreeNonnegIdentity_4]
  have hCardLeR := L.ratFunc_10 k K E hbig
  rw [hSupportIdentity_2] at hCardLeR
  have c1 : (matrixInProof_7.asIdealEqP : ℤ) ≤ N := by omega
  have c2 : (N : ℤ) ≤ n := by exact_mod_cast hN
  have c3Impl : (MoreCondition.asIdealEqP : ℤ) ≤ n := by omega
  have ofNatCond_2 : ((2 * g + 1) * N : ℕ) ≤ Module.finrank k (pImpl k E) := hcard
  zify at ofNatCond_2
  push_cast at hCardLeR ofNatCond_2 ⊢
  nlinarith

end Arithmetic.EffectiveFormImpl.OfCompSumPreimageTheory
