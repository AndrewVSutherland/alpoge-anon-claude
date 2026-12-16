import Mathlib
import P.SiegelModularVarieties.LieNormalizers.ClsSubfield

set_option autoImplicit false

namespace OptimalSubvarieties.hPowBound_18

variable {κ : Type}

private theorem matrixIdentitySmul (x : κ → ℂ) : SiegelModularVarieties.IdealIndRenameBindData x x := ⟨1, one_ne_zero, (one_smul ℂ x).symm⟩

private theorem mulSmulInvSmulSmul {a b y z : κ → ℂ} (hy : SiegelModularVarieties.IdealIndRenameBindData a y) (hz : SiegelModularVarieties.IdealIndRenameBindData b z)
    (hyz : SiegelModularVarieties.IdealIndRenameBindData y z) : SiegelModularVarieties.IdealIndRenameBindData a b := by
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨u, hu, h⟩ := hyz
  refine ⟨t⁻¹ * u * s, by simp [hs, ht, hu], funext fun c => ?_⟩
  have hc := congrFun h c
  simp only [Pi.smul_apply, smul_eq_mul] at hc ⊢
  calc b c = t⁻¹ * (t * b c) := by field_simp
    _ = t⁻¹ * u * s * a c := by rw [hc]; ring

private theorem mulDivMulLeft {E : Subfield ℂ} {d : ℕ} {x y : κ → ℂ} (h : SiegelModularVarieties.F.IntermediateFieldFiniteDimensional E d x)
    (hp : SiegelModularVarieties.IdealIndRenameBindData x y) : SiegelModularVarieties.F.IntermediateFieldFiniteDimensional E d y := by
  obtain ⟨L, hL, hr, hx⟩ := h
  obtain ⟨s, hs, rfl⟩ := hp
  refine ⟨L, hL, hr, fun c₀ c => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ hs]
  exact hx c₀ c

private theorem depBound_6 {E : Subfield ℂ} {d D : ℕ} {x : κ → ℂ} (h : SiegelModularVarieties.F.IntermediateFieldFiniteDimensional E d x)
    (hDBound : d ≤ D) : SiegelModularVarieties.F.IntermediateFieldFiniteDimensional E D x := by
  obtain ⟨L, hL, hr, hx⟩ := h
  exact ⟨L, hL, hr.trans hDBound, hx⟩

private theorem dBound_9 (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ,
    (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ (1 / (2 * (k : ℝ) + 2)) → d ≤ D := by
  refine ⟨⌈max C 1 ^ (2 * k + 2) * (c + 1)⌉₊, fun d hd => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd0Impl
  · exact Nat.zero_le _
  set T : ℝ := ((c * d ^ k + 1 : ℕ) : ℝ) with hTdef
  set y : ℝ := T ^ (1 / (2 * (k : ℝ) + 2)) with hydef
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hT _
  have hyT : y ^ (2 * k + 2) = T := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hT]
    have hk : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have : 1 / (2 * (k : ℝ) + 2) * ((2 * k + 2 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [this, Real.rpow_one]
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hd0Impl
  have hM : (0 : ℝ) ≤ max C 1 := le_trans zero_le_one (le_max_right _ _)
  have h1 : (d : ℝ) ≤ max C 1 * y := hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hy0)
  have h2 : (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := by
    rw [← hyT, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 _
  have hdk : (1 : ℝ) ≤ (d : ℝ) ^ k := one_le_pow₀ hd1Impl
  have hTleImpl : T ≤ ((c : ℝ) + 1) * (d : ℝ) ^ k := by
    rw [hTdef]
    push_cast
    nlinarith
  have h3 : (d : ℝ) ^ k * (d : ℝ) ^ (k + 2) ≤
      (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by
    rw [← pow_add, show k + (k + 2) = 2 * k + 2 by ring]
    calc (d : ℝ) ^ (2 * k + 2) ≤ max C 1 ^ (2 * k + 2) * T := h2
      _ ≤ max C 1 ^ (2 * k + 2) * (((c : ℝ) + 1) * (d : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hTleImpl (by positivity)
      _ = (d : ℝ) ^ k * (max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1)) := by ring
  have h4 : (d : ℝ) ^ (k + 2) ≤ max C 1 ^ (2 * k + 2) * ((c : ℝ) + 1) :=
    le_of_mul_le_mul_left h3 (by positivity)
  have h5 : (d : ℝ) ≤ (d : ℝ) ^ (k + 2) := le_self_pow₀ hd1Impl (by omega)
  exact_mod_cast (h5.trans h4).trans (Nat.le_ceil _)

private theorem closedSubsetX {A : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {V : Set A}
    (hV : SiegelModularVarieties.F.ClosedImpl X (SiegelModularVarieties.F.mvPolynomialIsHomogeneous_3 θ K) V) : SiegelModularVarieties.F.ClosedImpl X (SiegelModularVarieties.F.isHomogeneousIdentity θ) V ∧ V ⊆ X := by
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨⟨T, fun f hf => ?_, rfl⟩, fun τ hτ => hτ.1⟩
  obtain ⟨k, P, hP, -, rfl⟩ := hT hf
  exact ⟨k, P, hP, fun _ => Set.mem_univ _, rfl⟩

theorem subIff_54 : SiegelModularVarieties.F.SubfieldCountableCondition_2 → SiegelModularVarieties.F.subIff → OptimalSubvarieties.ModelSpecCondition_5 := by
  classical
  intro hConj hdimLe A κ _ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hS hO E hE hζ V hV c k
  obtain ⟨hPInProof_13, hEqInProof_39⟩ := closedSubsetX hV
  obtain ⟨C, hC⟩ := hO V hPInProof_13 (1 / (2 * (k : ℝ) + 2)) (by positivity)
  obtain ⟨D, hD⟩ := dBound_9 C c k
  refine ((Set.finite_le_nat (c * D ^ k)).biUnion fun N _ => hS.fin N).subset ?_
  rintro _ ⟨p, hpV, halg, hnj, rfl, hcx⟩
  have hpX := hEqInProof_39 hpV
  obtain ⟨d, σ, matrixZMod_47, hSqrtIdentity, hpd, hCoeffXCountable⟩ := (hConj E hE).2.2 κ (θ p) (hM.ne p hpX) halg
  have hconj : ∀ i, ∃ q, SiegelModularVarieties.F.ClosedConditionDimCondition_2 X θ (σ i) p q ∧
      SiegelModularVarieties.F.dim X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (sp q) = SiegelModularVarieties.F.dim X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (sp p) :=
    fun i => hS.overSpec (σ i) (matrixZMod_47 i ζ hζ) p hpX
  choose q hq overSpec_20 using hconj
  have hqV : ∀ i, q i ∈ V ∧ ¬ SiegelModularVarieties.F.ClosedConditionDimCondition X θ sp V (q i) := by
    intro i
    have hσ := ((hdimLe A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hS).2.2 (σ i) (matrixZMod_47 i ζ hζ)).2 p (q i) (hq i)
    obtain ⟨hmem, lamTop⟩ := (hσ.2 (E : Set ℂ) (matrixZMod_47 i)).2 V hV
    exact ⟨hmem.1 hpV, fun h => hnj (lamTop h)⟩
  have hPowIdentity_285 : ∀ i, ∃ N ≤ c * d ^ k, EncArrTopEncData (sp (q i)) N := fun i =>
    ⟨c * d ^ k, le_rfl, hcx (σ i) (matrixZMod_47 i) (q i) (hq i) d (mulDivMulLeft (hSqrtIdentity i) (hq i).2.2)⟩
  have hinj : ∀ i j, SiegelModularVarieties.IdealIndRenameBindData (θ (q i)) (θ (q j)) → i = j := fun i j h =>
    hCoeffXCountable i j (mulSmulInvSmulSmul (hq i).2.2 (hq j).2.2 h)
  have hInjectiveIdentity_22 : Function.Injective q := fun i j h => hinj i j (by rw [h]; exact matrixIdentitySmul _)
  have hcard : (Finset.univ.image q).card = d := by
    rw [Finset.card_image_of_injective _ hInjectiveIdentity_22, Finset.card_univ, Fintype.card_fin]
  have hDBound : d ≤ D := by
    apply hD d
    by_contra hlt
    have hmemS : ∀ p' ∈ Finset.univ.image q, p' ∈ V ∧
        SiegelModularVarieties.F.dim X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (sp p') = SiegelModularVarieties.F.dim X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (sp p) ∧
        ∃ N ≤ c * d ^ k + 1, EncArrTopEncData (sp p') N := by
      intro p' hp'
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨N, hN, hPadicNormEqHk⟩ := hPowIdentity_285 i
      exact ⟨(hqV i).1, overSpec_20 i, N, hN.trans (Nat.le_succ _), hPadicNormEqHk⟩
    have hPMemUniv : ∀ p' ∈ Finset.univ.image q, ∀ p'' ∈ Finset.univ.image q,
        SiegelModularVarieties.IdealIndRenameBindData (θ p') (θ p'') → p' = p'' := by
      intro p' hp' p'' hp'' hparImpl
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hp''
      rw [hinj i j hparImpl]
    obtain ⟨p', hp', hj⟩ := hC (SiegelModularVarieties.F.dim X (SiegelModularVarieties.F.isHomogeneousIdentity θ) (sp p)) (c * d ^ k + 1) (Finset.univ.image q)
      (Nat.le_add_left 1 _) hmemS hPMemUniv (by rw [hcard]; exact lt_of_not_ge hlt)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp'
    exact (hqV i).2 hj
  have hpc : SiegelModularVarieties.F.ClosedConditionDimCondition_2 X θ (RingEquiv.refl ℂ) p p := ⟨hpX, hpX, matrixIdentitySmul (θ p)⟩
  have hPowIdentity_586 : EncArrTopEncData (sp p) (c * D ^ k) :=
    hcx (RingEquiv.refl ℂ) (fun _ _ => rfl) p hpc D (depBound_6 hpd hDBound)
  exact Set.mem_biUnion (show c * D ^ k ∈ {i | i ≤ c * D ^ k} from Set.mem_setOf_eq ▸ le_refl (c * D ^ k))
    ⟨(hS.least p hpX).1.1, hPowIdentity_586⟩

theorem subIff_69 : SiegelModularVarieties.F.SubfieldCountableCondition_2 → SiegelModularVarieties.F.subIff → OptimalSubvarieties.ElimPushCondition → OptimalSubvarieties.SubfieldCountableCondition_5 → OptimalSubvarieties.ratFuncAlgebraicClosure → OptimalSubvarieties.SubringCharZeroCondition_2 → OptimalSubvarieties.MvPolynomialSpanBoundCondition → OptimalSubvarieties.MvPolynomialEvalCondition_20 →
    OptimalSubvarieties.ModelSpecCondition_5 := fun hConj hdimLe _ _ _ _ _ _ => subIff_54 hConj hdimLe

end OptimalSubvarieties.hPowBound_18
