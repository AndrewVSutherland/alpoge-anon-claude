module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.ModularForm

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open Corollaries.CuspFunctionAddCuspFunctionSmulTheory
open scoped MatrixGroups ModularForm

theorem formHeightHlead : ArithmeticConditionCondition_91 := by
  classical
  intro hMod hInt xRepInProof_5 cardCondition_61 formHeightImpl supportRenameOfInjective_2 reflInProof_14 hclosedInProof_4 p n s k _ κ ρ S J a b c F _ _ φ j x y τ w hp hT
    hκ hρ hc ha hb haJ hbJImpl hlead hj hx hy valuationWithZero_4 hAevalEqPow hxw hyw hzeroImpl
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hp0 : 0 < p := by omega
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  set M : ℕ := p ^ 8 with hM
  have hM0Impl : M ≠ 0 := by positivity
  obtain ⟨L, v, hvImpl, algebraMapCoordBlowupChartRing, hPowEqPowLtPowLeft_3, hint, hvalImpl⟩ := supportRenameOfInjective_2 F φ w M (Nat.one_le_iff_ne_zero.mpr hM0Impl)
  set ζ : ℂ := Complex.exp (2 * π * Complex.I / M) with hζ
  have hIsPrimitiveRootEqIsPrimitiveRoot : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM0Impl
  have hIsPrimitiveRootEqMapOfInjective : ζ ∈ L := hPowEqPowLtPowLeft_3 ζ hIsPrimitiveRootEqIsPrimitiveRoot.pow_eq_one
  set hAddValuation_19 : L := ⟨ζ, hIsPrimitiveRootEqMapOfInjective⟩
  have hIsPrimitiveRootIdentity_3 : IsPrimitiveRoot hAddValuation_19 M := IsPrimitiveRoot.coe_submonoidClass_iff.mp hIsPrimitiveRootEqIsPrimitiveRoot
  have hValuationEqInlInr : v hAddValuation_19 = 1 := oneIdentity_184 v hM0Impl hIsPrimitiveRootIdentity_3.pow_eq_one
  have hNeZeroDistinct_11 : hAddValuation_19 ≠ 0 := hIsPrimitiveRootIdentity_3.ne_zero hM0Impl
  have hvp : v (p : L) = 1 := (hvalImpl (p : F) (p : L) (by simp)).2 hAevalEqPow
  have hExpIdentity_5 : v (M : L) = 1 := by simp [hM, hvp]
  have hpL : (p : L) ≠ 0 := fun h => by simp [h] at hvp
  have rpowLeRpowOfExponentLe : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp
  have hZModEqBy_16 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L := by
    apply hPowEqPowLtPowLeft_3
    rw [hM, pow_succ', pow_mul, rpowLeRpowOfExponentLe, one_pow]
  have hByIdentity_613 : ∀ b : subringInProof_6 p, (b : ℂ) ∈ L := by
    have hle : subringInProof_6 p ≤ L.toSubring := by
      unfold subringInProof_6
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hZModEqBy_16)
    exact fun b => hle b.2
  have hIsIntegralEqBy_27 : ∀ b : subringInProof_6 p, IsIntegral ℤ (b : ℂ) := by
    have hi : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) :=
      IsIntegral.of_pow hp0 (by rw [rpowLeRpowOfExponentLe]; exact isIntegral_one)
    have hle : subringInProof_6 p ≤ (integralClosure ℤ ℂ).toSubring := by
      unfold subringInProof_6
      exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hi)
    exact fun b => hle b.2
  set B := subringInProof_152 v hvImpl with hB
  have hByIdentity_89 : ∀ i : ℕ, ((p : L) ^ i)⁻¹ ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
  have hSubring_2 : ∀ b : subringInProof_6 p, (⟨b, hByIdentity_613 b⟩ : L) ∈ B := fun b => hint _ (hIsIntegralEqBy_27 b)
  have hPowIdentity_169 : ∀ i : ℕ, hAddValuation_19 ^ i ∈ B := fun i => by
    change v _ ≤ 1
    rw [map_pow, hValuationEqInlInr, one_pow]
  obtain ⟨K, _, χ, hχ⟩ := hclosedInProof_4 p L v hvImpl hByIdentity_613 hint
  have hPowIdentity_146 : χ (p : subringInProof_6 p) ≠ 0 := by
    intro h
    rw [hχ (p : subringInProof_6 p) (p : L) (by simp), hvp] at h
    exact lt_irrefl _ h
  choose ofRealIdentity hc1 hc2Impl hc3 hc4Impl using fun γ : SL(2, ZMod p) => cardCondition_61 p n s k κ ρ S γ hMod hp hT hκ hρ
  set t : ℕ := (n + p * s) / 24 with ht
  let algebraMapInProof : SL(2, ZMod p) → ℕ → (Fin 3 → ZMod p) → L := fun γ m z =>
    ((p : L) ^ 6)⁻¹ * ⟨(p : ℂ) ^ 6 * ofRealIdentity γ m z, hByIdentity_613 ⟨_, hc2Impl γ m z⟩⟩
  have hAlgebraMapLeT : ∀ γ m z, ((algebraMapInProof γ m z : L) : ℂ) = ofRealIdentity γ m z := by
    intro γ m z
    simp only [algebraMapInProof]
    push_cast
    field_simp
  have hAlgebraMapEqMulMem_2 : ∀ γ m z, algebraMapInProof γ m z ∈ B := fun γ m z => B.mul_mem (hByIdentity_89 6) (hSubring_2 ⟨_, hc2Impl γ m z⟩)
  let zMod_278 := {γ : SL(2, ZMod p) // ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0}
  have hAlgebraMapIdentity_218 : ∀ i : zMod_278, ∃ z, v (algebraMapInProof i.1 t z) = 1 := by
    intro i
    obtain ⟨z, hz⟩ := hlead i.1 i.2 K χ (fun z => ⟨(p : ℂ) ^ 6 * ofRealIdentity i.1 t z, hc2Impl i.1 t z⟩) hPowIdentity_146
      (fun z => by
        change (p : ℂ) ^ 6 * ofRealIdentity i.1 t z = _
        rw [hc4Impl i.1 z])
    refine ⟨z, ?_⟩
    have h1 : v ⟨(p : ℂ) ^ 6 * ofRealIdentity i.1 t z, hByIdentity_613 ⟨_, hc2Impl i.1 t z⟩⟩ = 1 :=
      le_antisymm (hint _ (hIsIntegralEqBy_27 ⟨_, hc2Impl i.1 t z⟩)) (not_lt.mp fun h => hz ((hχ _ _ rfl).mpr h))
    simp only [algebraMapInProof, map_mul, map_inv₀, map_pow, hvp, one_pow, inv_one, one_mul, h1]
  have hCardEqBy_94 : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Fin 2 → Fin 2 → ZMod p) :=
          Fintype.card_le_of_injective (fun g : SL(2, ZMod p) => (g : Fin 2 → Fin 2 → ZMod p))
            Subtype.val_injective
      _ = p ^ 4 := by simp [ZMod.card]; ring
  have hcard1 : Fintype.card zMod_278 * Fintype.card (Fin 3 → ZMod p) < M := by
    have h2 : Fintype.card (Fin 3 → ZMod p) = p ^ 3 := by simp [ZMod.card]
    calc _ ≤ p ^ 4 * p ^ 3 := by
          rw [h2]; exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans hCardEqBy_94)
      _ < p ^ 8 := by rw [← pow_add]; exact Nat.pow_lt_pow_right hp1 (by norm_num)
  obtain ⟨e, he⟩ := reflInProof_14 L v zMod_278 (Fin 3 → ZMod p) (fun i z => algebraMapInProof i.1 t z) M hAddValuation_19 hvImpl hIsPrimitiveRootIdentity_3 hExpIdentity_5
    hcard1 (fun i z => hAlgebraMapEqMulMem_2 i.1 t z) hAlgebraMapIdentity_218
  let zModAlgebraMap_2 : SL(2, ZMod p) → L := fun γ => ∑ z, hAddValuation_19 ^ e z * algebraMapInProof γ t z
  have hConstL_7 : ∀ γ, zModAlgebraMap_2 γ ∈ B := fun γ =>
    B.sum_mem fun z _ => B.mul_mem (hPowIdentity_169 _) (hAlgebraMapEqMulMem_2 γ t z)
  obtain ⟨q, hq⟩ : 24 ∣ n + p * s := by
    rcases hT with ⟨hn, h8Impl, ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩⟩ <;> omega
  have cardLeOfAddLeRight : t = q := by rw [ht, hq]; omega
  set r : ℕ := (n + p * s) / 2 with hr
  have hrq : r = 12 * q := by rw [hr, hq]; omega
  have hQParam : n ≤ 19 := by rcases hT.1 with h | h | h | h <;> omega
  set m' : ℕ := (p - n) / 2 + 1 with hm'
  let periodPairWeierstrassP_2 : L := ⟨φ x, algebraMapCoordBlowupChartRing x⟩
  let germInProof : L := ⟨φ j, algebraMapCoordBlowupChartRing j⟩
  have hvj : 1 < v germInProof := (hvalImpl j germInProof rfl).1 valuationWithZero_4
  have hMapZeroDistinct_18 : germInProof ≠ 0 := fun h => by rw [h, map_zero] at hvj; linarith
  have hvx : v periodPairWeierstrassP_2 < 1 := by
    by_cases hx0 : x = 0
    · have : periodPairWeierstrassP_2 = 0 := by ext; simp [periodPairWeierstrassP_2, hx0]
      rw [this, map_zero];      norm_num
    · have hinv : 1 < w.valuation F x⁻¹ := by
        rw [map_inv₀]
        exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr hx0)).mpr hxw
      have h1 := (hvalImpl x⁻¹ periodPairWeierstrassP_2⁻¹ (by simp [periodPairWeierstrassP_2])).1 hinv
      have hRootDistinct_2 : periodPairWeierstrassP_2 ≠ 0 := fun h => by rw [h, _root_.inv_zero, map_zero] at h1; linarith
      rw [map_inv₀] at h1
      exact (one_lt_inv₀ (v.pos hRootDistinct_2)).mp h1
  let linearMapFstAdd : L := periodPairWeierstrassP_2 / germInProof ^ (p - 1)
  have hvs : v linearMapFstAdd < 1 := by
    have h1 : 1 ≤ v germInProof ^ (p - 1) := one_le_pow₀ hvj.le
    calc v linearMapFstAdd = v periodPairWeierstrassP_2 / v germInProof ^ (p - 1) := by simp [linearMapFstAdd, map_div₀, map_pow]
      _ ≤ v periodPairWeierstrassP_2 := div_le_self (v.nonneg _) h1
      _ < 1 := hvx
  have hConstL_6 : linearMapFstAdd ∈ B := hvs.le
  let constL : SL(2, ZMod p) → L := fun γ =>
    (if (a ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0) +
      (if (b ᵥ* γ.1) 0 = 0 then ((p : L) ^ 12)⁻¹ else 0)
  have hConstLIdentity : ∀ γ, constL γ ∈ B := fun γ =>
    B.add_mem (by split_ifs; exacts [hByIdentity_89 12, B.zero_mem])
      (by split_ifs; exacts [hByIdentity_89 12, B.zero_mem])
  have hZMod_6 : ∀ (γ : SL(2, ZMod p)) (u : Fin 2 → ZMod p), u ≠ 0 → u ᵥ* γ.1 ≠ 0 := by
    intro γ u hu h
    apply hu
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have : (u ᵥ* γ.1) ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 = 0 ᵥ* (γ⁻¹ : SL(2, ZMod p)).1 := by rw [h]
    rwa [Matrix.vecMul_vecMul, hγ, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  have hUnivGtGood : ∀ γ : SL(2, ZMod p), ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 = 0 →
      constL γ = ((p : L) ^ 12)⁻¹ := by
    intro γ h10Impl
    have hγ : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hγ' : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have weierstrassPInProof_12 : ∀ (u : Fin 2 → ZMod p) (d : ZMod p), u ᵥ* J = d • u →
        (u ᵥ* γ.1) ᵥ* ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) = d • (u ᵥ* γ.1) := by
      intro u d hu
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hγ, Matrix.one_mul,
        ← Matrix.vecMul_vecMul, hu, Matrix.smul_vecMul]
    have hNeInProof := hZMod_6 γ
    obtain ⟨h1, h2⟩ := notZModNatCastEqZeroIff (by omega) _ (a ᵥ* γ.1) (b ᵥ* γ.1) c hc (hNeInProof a ha)
      (hNeInProof b hb) (weierstrassPInProof_12 a c haJ) (weierstrassPInProof_12 b (-c) hbJImpl)
    rcases h2 h10Impl with h | h
    · have h' : ¬ (b ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h, h'⟩
      simp [constL, h, h']
    · have h' : ¬ (a ᵥ* γ.1) 0 = 0 := fun h' => h1 ⟨h', h⟩
      simp [constL, h, h']
  let zModConstL : SL(2, ZMod p) → Fin 2 → L := fun γ => ![zModAlgebraMap_2 γ ^ (12 * p), constL γ - linearMapFstAdd]
  have hByIdentity_491 : ∀ γ i, v (zModConstL γ i) ≤ 1 := by
    intro γ i
    fin_cases i
    · exact B.pow_mem (hConstL_7 γ) _
    · exact B.sub_mem (hConstLIdentity γ) hConstL_6
  have hConstL_4 : ∀ γ, ∃ i, v (zModConstL γ i) = 1 := by
    intro γ
    by_cases hg : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0
    · refine ⟨0, ?_⟩
      change v (zModAlgebraMap_2 γ ^ (12 * p)) = 1
      rw [map_pow, he ⟨γ, hg⟩, one_pow]
    · refine ⟨1, ?_⟩
      change v (constL γ - linearMapFstAdd) = 1
      have hPowEqMapInv : v ((p : L) ^ 12)⁻¹ = 1 := by rw [map_inv₀, map_pow, hvp, one_pow, inv_one]
      rw [hUnivGtGood γ (not_not.mp hg), subIdentity_121 v hvImpl (by rw [hPowEqMapInv]; exact hvs), hPowEqMapInv]
  have hcard2 : Fintype.card SL(2, ZMod p) * Fintype.card (Fin 2) < M := by
    calc _ ≤ p ^ 4 * 2 := by rw [Fintype.card_fin]; exact Nat.mul_le_mul_right _ hCardEqBy_94
      _ < p ^ 4 * p ^ 4 := Nat.mul_lt_mul_of_pos_left (by
          calc 2 < p := by omega
            _ ≤ p ^ 4 := Nat.le_self_pow (by norm_num) p) (by positivity)
      _ ≤ p ^ 8 := by rw [← pow_add]
  obtain ⟨f2, hf2⟩ := reflInProof_14 L v SL(2, ZMod p) (Fin 2) zModConstL M hAddValuation_19 hvImpl hIsPrimitiveRootIdentity_3 hExpIdentity_5 hcard2 hByIdentity_491 hConstL_4
  let complexInProof_38 : L := hAddValuation_19 ^ f2 1 * (hAddValuation_19 ^ f2 0)⁻¹
  have hMulMemIdentity_9 : complexInProof_38 ∈ B := B.mul_mem (hPowIdentity_169 _) (by
    change v _ ≤ 1
    rw [map_inv₀, map_pow, hValuationEqInlInr, one_pow, inv_one])
  have hlam : ∀ γ, v (zModAlgebraMap_2 γ ^ (12 * p) + complexInProof_38 * (constL γ - linearMapFstAdd)) = 1 := by
    intro γ
    have h := hf2 γ
    rw [Fin.sum_univ_two] at h
    have heq : zModAlgebraMap_2 γ ^ (12 * p) + complexInProof_38 * (constL γ - linearMapFstAdd) =
        (hAddValuation_19 ^ f2 0)⁻¹ * (hAddValuation_19 ^ f2 0 * zModConstL γ 0 + hAddValuation_19 ^ f2 1 * zModConstL γ 1) := by
      simp only [zModConstL, complexInProof_38, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
    rw [heq, map_mul, h, mul_one, map_inv₀, map_pow, hValuationEqInlInr, one_pow, inv_one]
  let red : SL(2, ℤ) → SL(2, ZMod p) := fun γ =>
    SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let f : SL(2, ℤ) → ℍ → ℂ := fun γ τ =>
    ∑ z, ζ ^ e z * ∑ h ∈ S, zMod_13 ρ (h * red γ) (dualInProof κ s τ) z
  let c' : SL(2, ℤ) → ℕ → ℂ := fun γ m => ∑ z, ζ ^ e z * ofRealIdentity (red γ) m z
  have hsum : ∀ γ (τ : ℍ), HasSum (fun m => c' γ m * Function.Periodic.qParam p τ ^ m)
      (f γ τ) := by
    intro γ τ
    have := hasSum_sum (s := Finset.univ) fun z _ => (hc1 (red γ) τ z).mul_left (ζ ^ e z)
    convert this using 1
    funext m
    simp only [c', Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have integerInProof_20 : ∀ γ δ : SL(2, ℤ), f γ ∣[(k : ℤ)] δ = f (γ * δ) := by
    intro γ δ
    funext τ
    rw [ModularForm.SL_slash_apply]
    have hθ : ∀ y, dualInProof κ s (δ • τ) y * denom δ τ ^ (-(k : ℤ)) =
        zMod_13 ρ (red δ) (dualInProof κ s τ) y := by
      intro y
      have := (hMod p n s k κ ρ hp hT hκ hρ).1 δ τ y
      simpa only [ModularForm.SL_slash_apply] using this
    simp only [f, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← zModIdentity_46]
    simp only [hθ]
    rw [zModIdentity_45]
    simp [red, map_mul, mul_assoc]
  have hGamma : ∀ γ ∈ CongruenceSubgroup.Gamma p, f γ = f 1 := by
    intro γ hγ
    have h1 : red γ = 1 := CongruenceSubgroup.Gamma_mem'.mp hγ
    have h2 : red 1 = 1 := map_one _
    simp only [f, h1, h2]
  obtain ⟨g₀, hg₀, hBasisKaehlerEqBy⟩ := formHeightImpl p (k : ℤ) f c' hp1.le hsum integerInProof_20 hGamma
  obtain ⟨efImpl, hef1, hConstL_11, hConstL_9, hConstL_10⟩ := xRepInProof_5 p (by omega)
  obtain ⟨P, submoduleInProof_189, hPinfEqMax, hAddBound_24, hQExpansionEqPowerSeries_3⟩ := modularFormEqAnalyticAt formHeightImpl p r (3 * m') hp1.le
  obtain ⟨Q, ZmultiplesCarrier, hValGt, hZMod_12, hExpEqLogLeIffLeExp_2⟩ :=
    modularFormEqAnalyticAt formHeightImpl p r (3 * (p - 1) + 3 * m') hp1.le
  have hSIdentity_5 : s = 1 ∧ k = 2 ∨ s = 17 ∧ k = 10 := by
    rcases hT.2.2 with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have evalInProof_32 : ((12 * (p * k) : ℕ) : ℤ) = ((12 * p : ℕ) : ℤ) * (k : ℤ) := by push_cast; ring
  have hMulEqAdd_18 : 12 * (p * k) = r * 12 + 3 * m' * 4 + 12 * (p - 1) := by
    rcases hSIdentity_5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hMulEqAdd_11 : 12 * (p * k) = r * 12 + (3 * (p - 1) + 3 * m') * 4 := by
    rcases hSIdentity_5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hWP : ((12 * (p * k) : ℕ) : ℤ) =
      ((r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4) + ((12 * (p - 1) : ℕ) : ℤ) := by
    rw [hMulEqAdd_18]; push_cast; ring
  have hWLePow : ((12 * (p * k) : ℕ) : ℤ) = (r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4 := by
    rw [hMulEqAdd_11]; push_cast; ring
  set lam : ℂ := (complexInProof_38 : ℂ) with hLamExp
  set intermediateFieldSubmatrix : ℂ := (linearMapFstAdd : ℂ) with constLInProof
  let Φ : ModularForm (Gamma p) ((12 * (p * k) : ℕ) : ℤ) :=
    ModularForm.mcast evalInProof_32.symm (g₀.pow (12 * p)) +
      lam • ModularForm.mcast hWP.symm (P.mul (efImpl a + efImpl b)) +
      (-(lam * intermediateFieldSubmatrix)) • ModularForm.mcast hWLePow.symm Q
  have hLamIdentity_47 : ⇑Φ = ⇑g₀ ^ (12 * p) + lam • (⇑P * (⇑(efImpl a) + ⇑(efImpl b))) +
      (-(lam * intermediateFieldSubmatrix)) • ⇑Q := by
    simp only [Int.natCast_mul, Nat.cast_ofNat, Int.natCast_add, _root_.neg_smul,
      FunLike.coe_add, ModularForm.coe_mcast, FunLike.coe_smul, ModularForm.coe_mul,
      FunLike.coe_neg, add_left_inj, Φ]
    exact ModularForm.coe_pow g₀ (12 * p)
  have hMulIdentity_324 : ∀ γ : SL(2, ℤ), ⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
      (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) +
        lam • ((⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(efImpl (a ᵥ* (red γ).1)) + ⇑(efImpl (b ᵥ* (red γ).1)))) +
        (-(lam * intermediateFieldSubmatrix)) • (⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ) := by
    intro γ
    have h1 : (⇑g₀ ^ (12 * p)) ∣[((12 * (p * k) : ℕ) : ℤ)] γ = (⇑g₀ ∣[(k : ℤ)] γ) ^ (12 * p) := by
      rw [evalInProof_32]
      exact powIdentity_181 _ _ _ _
    have h2 : (⇑P * (⇑(efImpl a) + ⇑(efImpl b))) ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        (⇑P ∣[(r : ℤ) * 12 + ((3 * m' : ℕ) : ℤ) * 4] γ) *
          (⇑(efImpl (a ᵥ* (red γ).1)) + ⇑(efImpl (b ᵥ* (red γ).1))) := by
      rw [hWP, ModularForm.mul_slash_SL2, SlashAction.add_slash, hConstL_11 a γ ha, hConstL_11 b γ hb]
    have h3 : ⇑Q ∣[((12 * (p * k) : ℕ) : ℤ)] γ =
        ⇑Q ∣[(r : ℤ) * 12 + ((3 * (p - 1) + 3 * m' : ℕ) : ℤ) * 4] γ := by
      rw [hWLePow]
    rw [hLamIdentity_47, SlashAction.add_slash, SlashAction.add_slash, ModularForm.SL_smul_slash,
      ModularForm.SL_smul_slash, h1, h2, h3]
  have hper : ∀ u, AnalyticAt ℂ (cuspFunction p ⇑(efImpl u)) 0 := fun u =>
    ModularFormClass.analyticAt_cuspFunction_zero (efImpl u) (by exact_mod_cast hp0) (by simp)
  have hQExpansionIdentity_3 : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) =
      PowerSeries.mk (c' γ) ^ (12 * p) +
        lam • (PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * submoduleInProof_189) *
          (qExpansion p ⇑(efImpl (a ᵥ* (red γ).1)) + qExpansion p ⇑(efImpl (b ᵥ* (red γ).1)))) +
        (-(lam * intermediateFieldSubmatrix)) • PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.X ^ (p * r) * ZmultiplesCarrier) := by
    intro γ
    obtain ⟨hPolynomialEqZero_2, hGLeMul_2⟩ := hBasisKaehlerEqBy γ
    obtain ⟨hPa, realInProof_31⟩ := hQExpansionEqPowerSeries_3 γ
    obtain ⟨hQa, hQq⟩ := hExpEqLogLeIffLeExp_2 γ
    have hpowImpl := analyticAtEqQExpansion p _ hPolynomialEqZero_2 (12 * p - 1)
    rw [show 12 * p - 1 + 1 = 12 * p by omega] at hpowImpl
    have hEa := analyticAtCuspFunction (hper (a ᵥ* (red γ).1)) (hper (b ᵥ* (red γ).1))
    have hpreimageSub := analyticAtCuspFunction_2 hPa hEa
    rw [hMulIdentity_324, qExpansion_add (analyticAtCuspFunction hpowImpl.1
        (analyticAtCuspFunction_3 _ hpreimageSub)) (analyticAtCuspFunction_3 _ hQa),
      qExpansion_add hpowImpl.1 (analyticAtCuspFunction_3 _ hpreimageSub), qExpansion_smul hpreimageSub,
      qExpansion_smul hQa, qExpansion_mul hPa hEa, qExpansion_add (hper _) (hper _), hpowImpl.2, hGLeMul_2,
      realInProof_31, hQq]
  let R : Subring ℂ := B.map L.subtype
  have injectiveAlgebraMap_25 : ∀ u : L, u ∈ B → (u : ℂ) ∈ R := fun u hu => ⟨u, hu, rfl⟩
  have hSC : ∀ z ∈ R, PowerSeries.C z ∈ (PowerSeries.map R.subtype).range := by
    intro z hz
    refine (powerSeriesIff_2 R _).mpr fun m => ?_
    rw [PowerSeries.coeff_C]
    split_ifs
    exacts [hz, R.zero_mem]
  have hIsIntegralEqBy_3 : ∀ T : PowerSeries ℤ,
      PowerSeries.map (Int.castRingHom ℂ) T ∈ (PowerSeries.map R.subtype).range := by
    intro T
    refine (powerSeriesIff_2 R _).mpr fun m => ?_
    rw [PowerSeries.coeff_map]
    simp
  have hDivMemIdentity_2 : ∀ γ m, c' γ m = ((∑ z, hAddValuation_19 ^ e z * algebraMapInProof (red γ) m z : L) : ℂ) := by
    intro γ m
    push_cast
    simp only [c', hAlgebraMapLeT]
    rfl
  have hConstL : ∀ γ m, c' γ m ∈ R := fun γ m => by
    rw [hDivMemIdentity_2]
    exact injectiveAlgebraMap_25 _ (B.sum_mem fun z _ => B.mul_mem (hPowIdentity_169 _) (hAlgebraMapEqMulMem_2 _ _ _))
  have argInProof_14 : ∀ (u : Fin 2 → ZMod p) (i : ℕ), u ≠ 0 → (qExpansion p ⇑(efImpl u)).coeff i ∈ R := by
    intro u i hu
    have h := injectiveAlgebraMap_25 (((p : L) ^ 12)⁻¹ * ⟨_, hByIdentity_613 ⟨_, hConstL_9 u i hu⟩⟩)
      (B.mul_mem (hByIdentity_89 12) (hSubring_2 ⟨_, hConstL_9 u i hu⟩))
    convert h using 1
    push_cast
    field_simp
  have hLamIdentity_12 : lam ∈ R := injectiveAlgebraMap_25 _ hMulMemIdentity_9
  have hSMemR : intermediateFieldSubmatrix ∈ R := injectiveAlgebraMap_25 _ hConstL_6
  have hmem : ∀ γ : SL(2, ℤ), qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ) ∈
      (PowerSeries.map R.subtype).range := by
    intro γ
    rw [hQExpansionIdentity_3 γ, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]
    refine Subring.add_mem _ (Subring.add_mem _ (Subring.pow_mem _
      ((powerSeriesIff_2 R _).mpr fun m => by rw [PowerSeries.coeff_mk]; exact hConstL γ m) _)
      (Subring.mul_mem _ (hSC _ hLamIdentity_12) (Subring.mul_mem _ (hIsIntegralEqBy_3 _) (Subring.add_mem _
        ((powerSeriesIff_2 R _).mpr fun m => argInProof_14 _ m (hZMod_6 _ a ha))
        ((powerSeriesIff_2 R _).mpr fun m => argInProof_14 _ m (hZMod_6 _ b hb)))))) ?_
    exact Subring.mul_mem _ (hSC _ (R.neg_mem (R.mul_mem hLamIdentity_12 hSMemR))) (hIsIntegralEqBy_3 _)
  have hcoefImpl : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ u : L,
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = u ∧ v u ≤ 1 := by
    intro γ i
    obtain ⟨u, hu, maxInProof_112⟩ := Subring.mem_map.mp ((powerSeriesIff_2 R _).mp (hmem γ) i)
    exact ⟨u, maxInProof_112.symm, hu⟩
  have hConstL_8 : ∀ γ, ∀ m < t, c' γ m = 0 := by
    intro γ m hm
    simp [c', hc3 (red γ) m _ hm]
  have hidx : 12 * p * t = p * r := by rw [cardLeOfAddLeRight, hrq]; ring
  have hConstL_2 : ∀ γ : SL(2, ℤ),
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff (p * r) =
        ((zModAlgebraMap_2 (red γ) ^ (12 * p) + complexInProof_38 * (constL (red γ) - linearMapFstAdd) : L) : ℂ) ∧
      ∀ i < p * r, (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    obtain ⟨h6Impl, hlowImpl⟩ := powerSeriesIdentity_40 (c' γ) t (12 * p) (hConstL_8 γ)
    rw [hidx] at h6Impl hlowImpl
    have hConstLEqQExpansion : ((constL (red γ) : L) : ℂ) = (qExpansion p ⇑(efImpl (a ᵥ* (red γ).1))).coeff 0 +
        (qExpansion p ⇑(efImpl (b ᵥ* (red γ).1))).coeff 0 := by
      rw [hConstL_10 _ (hZMod_6 _ a ha), hConstL_10 _ (hZMod_6 _ b hb)]
      simp only [constL]
      split_ifs <;> push_cast <;> simp
    have hSubmoduleEqPowerSeries : submoduleInProof_189.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hAddBound_24]
    have hCoeffEqPowerSeries_2 : ZmultiplesCarrier.coeff 0 = 1 := by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hZMod_12]
    have hCoeffNeHlead : c' γ t = ((zModAlgebraMap_2 (red γ) : L) : ℂ) := hDivMemIdentity_2 γ t
    rw [hQExpansionIdentity_3 γ]
    simp only [map_mul, map_pow, PowerSeries.map_X, mul_assoc]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, h6Impl,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
        ite_eq_left le_rfl,
        Nat.sub_self, powerSeriesEqCoeff, PowerSeries.coeff_map, map_add, hSubmoduleEqPowerSeries, hCoeffEqPowerSeries_2, ← hConstLEqQExpansion,
        hCoeffNeHlead]
      simp only [map_one, Int.cast_one, smul_eq_mul, one_mul, mul_one]
      rw [hLamExp, constLInProof]
      push_cast
      ring
    · rw [map_add, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_smul, hlowImpl i hi,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi),
        ite_eq_right (not_le.mpr hi)]
      ring
  have hConstL_3 : ∀ γ : SL(2, ℤ), ∃ (r' : ℕ) (u : L), v u = 1 ∧
      (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff r' = u ∧
      ∀ i < r', (qExpansion p (⇑Φ ∣[((12 * (p * k) : ℕ) : ℤ)] γ)).coeff i = 0 := fun γ =>
    ⟨p * r, _, hlam (red γ), (hConstL_2 γ).1, (hConstL_2 γ).2⟩
  have hθ : dualInProof κ s τ =
      (fun y : Fin 3 → ZMod p => expInProof_4 κ τ y * ModularForm.eta τ ^ s) := rfl
  have hf1 : f 1 τ = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have h0 := congrFun hzeroImpl z
    rw [Finset.sum_apply] at h0
    have h2 : red 1 = 1 := map_one _
    have : ∑ h ∈ S, zMod_13 ρ (h * red 1) (dualInProof κ s τ) z = 0 := by
      simp only [h2, mul_one, hθ, zModIdentity_46]
      rw [← Finset.sum_mul, h0, Pi.zero_apply, zero_mul]
    rw [this, mul_zero]
  have hg0 : g₀ τ = 0 := by rw [hg₀]; exact hf1
  have hAevalIdentity_62 : φ j ≠ 0 := fun h => hMapZeroDistinct_18 (by ext; simp [germInProof, h])
  have hkeyImpl : intermediateFieldSubmatrix * ModularForm.E₄ τ ^ (3 * (p - 1)) =
      φ x * ModularForm.discriminant τ ^ (p - 1) := by
    have hs : intermediateFieldSubmatrix = φ x / φ j ^ (p - 1) := by simp [intermediateFieldSubmatrix, linearMapFstAdd, periodPairWeierstrassP_2, germInProof]
    rw [hs, pow_mul, ← hj, mul_pow]
    field_simp
  have hConstL_5 : Φ τ = 0 := by
    have h := congrFun hLamIdentity_47 τ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul] at h
    rw [h, hg0, hPinfEqMax, hValGt, hef1 a τ ha, hef1 b τ hb, zero_pow (by positivity), pow_add]
    linear_combination
      (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m')) * hkeyImpl +
        (-lam * ModularForm.discriminant τ ^ r * ModularForm.E₄ τ ^ (3 * m') *
          ModularForm.discriminant τ ^ (p - 1)) * hx
  have hΔ : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  set μ : ℂ := (ModularForm.discriminant τ)⁻¹ ^ ((12 : ℕ) : ℂ)⁻¹ with hμ
  have hPowEqModularForm_2 : μ ^ 12 = (ModularForm.discriminant τ)⁻¹ := Complex.cpow_nat_inv_pow _ (by norm_num)
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hPowEqModularForm_2
    exact (inv_ne_zero hΔ) hPowEqModularForm_2.symm
  have hjc : (germInProof : ℂ) = μ ^ 12 * ModularForm.E₄ τ ^ 3 := by
    rw [hPowEqModularForm_2, ← hj]
    change φ j = _
    field_simp
  have hDL : ((1 : L) : ℂ) = μ ^ 12 * ModularForm.discriminant τ := by
    rw [hPowEqModularForm_2, inv_mul_cancel₀ hΔ]
    simp
  exact (hInt p (p * k) Φ L v τ μ germInProof 1 hp1.le hvImpl hμ0 hjc hDL hcoefImpl).2
    (by rw [AbsoluteValue.map_one]; exact hvj) hConstL_3 hConstL_5

end Corollaries
