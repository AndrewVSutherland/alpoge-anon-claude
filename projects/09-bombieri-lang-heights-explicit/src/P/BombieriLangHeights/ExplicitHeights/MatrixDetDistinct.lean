module
public import P.BombieriLangHeights.ExplicitHeights.ExistsHIAbsurd
public import P.BombieriLangHeights.ExplicitHeights.AevalDistinct

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights.LiftHeightTransferCondition
open AbcStatement NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.UltrafilterLogDerivatives

section Values
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

private theorem pointEq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [PointImpl.val, h]

private theorem mulIdentity_267 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [pointEq z (z.A.mul_mem ha hc), pointEq z ha, pointEq z hc, ← map_mul]
  rfl

private theorem powIdentity_90 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [pointEq z (z.A.pow_mem ha n), pointEq z ha, ← map_pow]
  rfl

private theorem valueEqZero_201 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]
  exact map_zero z.φ

end Values

private theorem factorialNonneg {F : Type} [Field F] (w : AbsoluteValue F ℝ) (S : ℕ) :
    0 ≤ evalNeTop w S := by
  unfold evalNeTop
  split_ifs <;> positivity

variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem matrixDetDistinct_3 (hG : ValuationCondition G) (hNormLeT_2 : HeightTransferImpl.FamValuationSubringCondition G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : EqnCondition_2 P m k u f) (heightLeFinrank : SizedImpl P T g₁ m k u f)
    {F : Type} [Field F] [NumberField F] (z : PointImpl P.K F) (hz : AlgOfSizeCondition (G g₁) (P.x ∘ T) z)
    (w : AbsoluteValue F ℝ) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.matrixDet (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, ∃ N' : ℕ, 0 < N' ∧ N' ≤ G g₁ ∧
        w (N' : F) * w (z.val (f i)) ≤
          evalNeTop w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.matrixDet (u ∘ I))) ^ m) := by
  classical
  have hgen : ∀ {c : P.K}, AlgOfSize g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    cMembership z hG hz hc
  obtain ⟨b, hb⟩ := Finite.exists_max (fun b' : Fin (P.M + 1) => w (z.val (P.x b')))
  have hxb := cMembershipNe z hG hz (heightLeFinrank.coord b).1 (heightLeFinrank.coord b).2 (P.x_ne b)
  have hPosIdentity_12 : 0 < w (z.val (P.x b)) := w.pos hxb.2
  let S := {I : Fin P.n → Fin t // P.matrixDet (u ∘ I) ≠ 0}
  have : Nonempty S := by
    obtain ⟨I, hI⟩ := matrixDetNeZero_8 hF
    exact ⟨⟨I, hI⟩⟩
  obtain ⟨⟨I, hI0⟩, hI⟩ := Finite.exists_max (fun I' : S => w (z.val (P.matrixDet (u ∘ I'.1))))
  have hJImpl := cMembershipNe z hG hz (heightLeFinrank.jac I I).1 (heightLeFinrank.jac I I).2.1 hI0
  have hIdealEqBy : 0 < w (z.val (P.matrixDet (u ∘ I))) := w.pos hJImpl.2
  refine ⟨b, I, hI0, hb, fun i => ?_⟩
  by_cases hfi : f i = 0
  · refine ⟨1, one_pos, le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g₁), ?_⟩
    rw [hfi, valueEqZero_201, map_zero, mul_zero]
    exact mul_nonneg (factorialNonneg w _) (by positivity)
  have hf := cMembershipNe z hG hz (heightLeFinrank.sec i).1 (heightLeFinrank.sec i).2 hfi
  have hfacInProof : 0 < w (z.val (f i)) := w.pos hf.2
  let E : FieldCharZeroCharZeroQuotData := indepInProof_9 P T hind
  let a : Fin (P.M + 1) ⊕ S → E.K :=
    Sum.elim (fun i' => P.x i' / P.x b) (fun I' => P.matrixDet (u ∘ I'.1) / P.matrixDet (u ∘ I))
  let c : Unit → E.K := fun _ => P.x b ^ k * P.matrixDet (u ∘ I) ^ m / f i
  let : Fintype S := Fintype.ofFinite S
  have hcardS : Fintype.card S ≤ t ^ P.n := by
    refine (Fintype.card_le_of_injective (Subtype.val : S → (Fin P.n → Fin t))
      Subtype.val_injective).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hcard := heightLeFinrank.card
  have hτ : Fintype.card E.τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have hfaImpl : E.FamImpl g₁ a := by
    refine ⟨hτ, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (i' | I')
      exacts [heightLeFinrank.ratio i' b, (heightLeFinrank.jac I I'.1).2.2]
  have hfc : E.FamImpl g₁ c := by
    refine ⟨hτ, ?_, fun _ => heightLeFinrank.quot I b i⟩
    rw [Fintype.card_unit]
    omega
  have hvalImpl : ∀ O : ValuationSubring (AlgebraicClosure E.K),
      (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → (∀ l, algebraMap E.K _ (a l) ∈ O) →
      ∃ l, 1 ≤ O.valuation (algebraMap E.K _ (c l)) := by
    intro O hQ ha
    let valuationSubringRatFunc_4 : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have inrInProof_38 : ∀ q : ℚ, (q : P.K) ∈ valuationSubringRatFunc_4 := fun q =>
      ValuationSubring.mem_comap.2 (by convert hQ q using 1; exact map_ratCast _ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ valuationSubringRatFunc_4 := fun i' => ValuationSubring.mem_comap.2 (ha (Sum.inl i'))
    have hI₀ : ∀ I' : Fin P.n → Fin t, P.matrixDet (u ∘ I') ≠ 0 →
        P.matrixDet (u ∘ I') / P.matrixDet (u ∘ I) ∈ valuationSubringRatFunc_4 := fun I' h =>
      ValuationSubring.mem_comap.2 (ha (Sum.inr ⟨I', h⟩))
    have hmem := ValuationSubring.mem_comap.1 (matrixDetMemO_3 hF valuationSubringRatFunc_4 inrInProof_38 b hb₀ I hI0 hI₀ i)
    refine ⟨(), oneLeValuation_2 O ?_ ?_⟩
    · refine (map_ne_zero_iff _ (algebraMap P.K (AlgebraicClosure P.K)).injective).2 ?_
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi
    · change (algebraMap P.K (AlgebraicClosure P.K)
        (P.x b ^ k * P.matrixDet (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact hmem
  have hOverBound : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | ⟨I', hI'⟩)
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, mulIdentity_267 z (hgen (heightLeFinrank.coord i').1) (hgen (heightLeFinrank.coord b).2), hxb.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one hPosIdentity_12).2 (hb i')
    · change w (z.val (P.matrixDet (u ∘ I') / P.matrixDet (u ∘ I))) ≤ 1
      rw [div_eq_mul_inv, mulIdentity_267 z (hgen (heightLeFinrank.jac I' I').1) (hgen (heightLeFinrank.jac I I).2.1), hJImpl.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one hIdealEqBy).2 (hI ⟨I', hI'⟩)
  obtain ⟨N', hN'le, hCardIdentity_58, l, hN'⟩ := hNormLeT_2 E g₁ _ Unit a c hfaImpl hfc hvalImpl F z w hz hOverBound
  refine ⟨N', hCardIdentity_58, hN'le, ?_⟩
  have hxA := hgen (heightLeFinrank.coord b).1
  have hJA := hgen (heightLeFinrank.jac I I).1
  have hN2 :
      w (N' : F) ≤ evalNeTop w (G g₁) * w (z.val (P.x b ^ k * P.matrixDet (u ∘ I) ^ m / f i)) := hN'
  have hc : z.val (P.x b ^ k * P.matrixDet (u ∘ I) ^ m / f i) =
      z.val (P.x b) ^ k * z.val (P.matrixDet (u ∘ I)) ^ m * (z.val (f i))⁻¹ := by
    rw [div_eq_mul_inv, mulIdentity_267 z (z.A.mul_mem (z.A.pow_mem hxA k) (z.A.pow_mem hJA m))
      (hgen (heightLeFinrank.sec i).2), mulIdentity_267 z (z.A.pow_mem hxA k) (z.A.pow_mem hJA m),
      powIdentity_90 z hxA, powIdentity_90 z hJA, hf.1]
  rw [hc, map_mul, map_mul, map_pow, map_pow, map_inv₀] at hN2
  calc w (N' : F) * w (z.val (f i))
      ≤ evalNeTop w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.matrixDet (u ∘ I))) ^ m *
          (w (z.val (f i)))⁻¹) * w (z.val (f i)) := mul_le_mul_of_nonneg_right hN2 hfacInProof.le
    _ = evalNeTop w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.matrixDet (u ∘ I))) ^ m) := by
      field_simp

end Arithmetic.ExplicitHeights.LiftHeightTransferCondition
