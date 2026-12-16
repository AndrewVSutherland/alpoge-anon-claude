import P.SiegelThetaBounds.ThetaCharacteristics.IsLeftIsTranscendenceBasis
import P.PureShimuraVarieties.SymplecticEmbeddings.FromBlocksCondition
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.R
open Matrix Complex Filter Topology SiegelModularVarieties.ThetaGaloisAction
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
variable {g : ℕ}

theorem submoduleEqMul_2 (l : ℕ) (τ : Pt g) (a : LtImpl g) : submoduleInProof_74 (2 * l) τ a = intermediateFieldInProof_2 τ (((4 * l : ℕ) : ℂ)⁻¹ • zeroLocusGt a) := by
  rw [← divEqInvMulAevalIdentityGt, submoduleInProof_74]; congr 1; ext i; push_cast; ring
theorem uMembership_4 : ∀ᶠ u in comap im atTop, u ∈ HsInProof := (eventually_gt_atTop (0 : ℝ)).comap im
theorem comapAtTop : (comap im atTop).NeBot := Filter.NeBot.comap_of_surj inferInstance im_surjective
theorem addEqW {f : ℂ → ℂ} {q : ℚ} (h : TendstoComapCondition f q) (n : ℕ) {a : ℂ} (H : ∀ u ∈ HsInProof, f u = ex a * f (u + n)) :
    ∃ w : ℤ, a + q * n = w := by
  obtain ⟨c, hc, h⟩ := h
  have := comapAtTop
  have h1 : Tendsto (fun u : ℂ => u + n) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have h2 := (h.comp h1).const_mul (ex (a + q * n))
  refine aEqN (mul_right_cancel₀ hc ((tendsto_nhds_unique_of_eventuallyEq h2 h ?_).trans (one_mul c).symm))
  filter_upwards [uMembership_4] with u hu
  have := valueNeZero (q * n)
  rw [Function.comp, H u hu, mul_add, addEqMul, addEqMul]; field_simp

theorem inlInrAbel (l1 : coefficientNormImpl) (l2Impl : TendstoFilterCondition) : SubringPrimeCondition_2 := by
  rintro g M ⟨expInProof_148, ⟨𝒯, ⟨hM, -⟩, -⟩, -⟩ c₀ τ z R e l s₀ N s hl lamInProof_80 - - hR inlInr hspImpl hτ hz hN ha
  obtain ⟨N₀, hR0Impl⟩ : ∃ N₀, R.1 = 1 + N₀ := ⟨R.1 - 1, by abel⟩
  have hχ := aevalIdentityIdentity_15 l1 (N := 2) (Or.inl hR)
  rw [hR0Impl, add_sub_cancel_left] at inlInr hspImpl ⊢
  have hH : ∀ u ∈ HsInProof, ∀ n : ℕ, u + n ∈ HsInProof := fun u hu n => by simpa [HsInProof] using hu
  have it : ∀ u ∈ HsInProof, ∀ n : ℕ, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, intermediateFieldInProof_2 (τ u) y =
      κ * intermediateFieldInProof_2 (τ (u + (n * e : ℕ))) (y + (n : ℂ) • matrixInProof_8 N₀ *ᵥ y) := fun u hu n => by
    induction n with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ n ih =>
      obtain ⟨κ, hκ, h⟩ := ih
      obtain ⟨a, -, b, -⟩ := hτ _ (hH u hu (n * e))
      obtain ⟨κ', hκ', h'⟩ := arithmeticActionDistinct l1 l2Impl R a hχ
      refine ⟨κ * κ', mul_ne_zero hκ hκ', fun y => ?_⟩
      rw [h, h', ← b, mul_assoc, hR0Impl, map_add, map_one, add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec,
        ← map_mul, inlInr, map_zero, zero_mulVec, smul_zero, add_zero, Nat.cast_succ n, add_smul, one_smul, add_assoc y,
        add_assoc u]
      congr 4; push_cast; ring
  obtain ⟨j, hj⟩ := addEqW hz e (a := 0) fun u hu => by rw [oneIdentity, one_mul, (hτ u hu).2.2.2]
  obtain ⟨M', rfl⟩ : ∃ M', M = 4 * M' := (Dvd.dvd.trans ⟨4, rfl⟩ expInProof_148 : 4 ∣ M)
  have hAlgebraMapNeZero : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hM0Impl : (M' : ℂ) ≠ 0 := by exact_mod_cast (by omega : M' ≠ 0)
  have := Fact.mk hl
  have nz : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n a b h =>
    absurd (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)
  have h2 : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz 2 two_pos (by omega)
  set W := s • N₀ - (-(2 * j)) • N with hW
  have key : ∀ a : LtImpl g, ((aevalIdentity_2 (W *ᵥ a) a : ℤ) : ZMod l) = 0 := fun a => by
    obtain ⟨η, D, k, q, hD, hq, hAdjoinMembership_3, b, t, ht, hQ⟩ := ha a
    set X := (4 : ℤ) • a + (2 * l : ℤ) • η with hX
    obtain ⟨w, hw⟩ := addEqW hq (2 * (4 * M') ^ 2 * l * e) (a := M' ^ 2 * aevalIdentity_2 (N₀ *ᵥ X) X / l) fun u hu => by
      obtain ⟨κ, hκ, h⟩ := it u hu (2 * (4 * M') ^ 2 * l)
      have Dt := subgroupGtArithmeticAction l1 (hτ _ (hH u hu (2 * (4 * M') ^ 2 * l * e))).1
      have hy := addSubgroupMembership hM fun j => ((c₀ j : ℕ) : ℤ)
      have e1 : ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • matrixInProof_8 N₀ *ᵥ (((4 * l : ℕ) : ℂ)⁻¹ • zeroLocusGt X) =
          (2 : ℂ) • ((4 * M' ^ 2 : ℕ) : ℂ) • zeroLocusGt (N₀ *ᵥ X) := by
        rw [mulVec_smul, matrixIdentity_73, smul_smul, smul_smul]; congr 1; push_cast; field_simp
      have e2 : ∀ y : idealMvPowerSeries_2 g → ℂ, ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • y =
          (2 * (4 * M' : ℕ) : ℂ) • (l : ℂ) • ((4 * M' : ℕ) : ℂ) • y := fun y => by
        rw [smul_smul, smul_smul]; congr 1; push_cast; ring
      simp only [detNeAlgebraMap, submoduleEqMul_2, spanBoundIdentity_2]
      rw [h, h, mul_div_mul_left _ _ hκ, e1, Dt.measureInProof_3 (addSubgroupMembership_4 _ (addSubgroupMembership_2 _)), e2,
        Dt.mapsToIdentity hy (addSubgroupMembership_4 l (matrixMemAddSubgroup _ hy)), mul_div_assoc, subringIdentityIdentity, subringIdentityIdentity_2, subringIdentity, matrixIdentity_73, dotProductIsSymmEq]
      congr 2
      rw [aevalIdentity_2]; generalize (N₀ *ᵥ X) ⬝ᵥ _ = p
      push_cast; field_simp
    have hMulIdentity_424 : (D : ℂ) * q = k * s₀ := by exact_mod_cast hAdjoinMembership_3
    have e1 : D * M' ^ 2 * aevalIdentity_2 (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j = D * l * w := by
      have : (D * M' ^ 2 * aevalIdentity_2 (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j : ℂ) = D * l * w := by
        push_cast at hw; field_simp at hw
        linear_combination D * hw - 32 * M' ^ 2 * l ^ 2 * k * hj - 32 * M' ^ 2 * l ^ 2 * e * hMulIdentity_424
      exact_mod_cast this
    have e2 : t * M' ^ 2 * (s * aevalIdentity_2 (N₀ *ᵥ X) X + 32 * j * aevalIdentity_2 (N *ᵥ a) a) = l * (w * t * s - 32 * M' ^ 2 * j * b) :=
      mul_left_cancel₀ (by exact_mod_cast hD.ne' : (D : ℤ) ≠ 0) (by
        linear_combination t * s * e1 - 32 * M' ^ 2 * j * hQ)
    have e3Impl := congrArg (Int.cast : ℤ → ZMod l) e2
    have e4 : ((aevalIdentity_2 (N₀ *ᵥ X) X : ℤ) : ZMod l) = 16 * aevalIdentity_2 (N₀ *ᵥ a) a := by
      simp only [hX, aevalIdentity_2, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat]
      ring
    have e5 : aevalIdentity_2 (W *ᵥ a) a = s * aevalIdentity_2 (N₀ *ᵥ a) a + 2 * j * aevalIdentity_2 (N *ᵥ a) a := by
      simp only [hW, aevalIdentity_2, sub_mulVec, smul_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat, Int.cast_pow, e4,
      zero_mul] at e3Impl
    have ht' : (t : ZMod l) ≠ 0 := fun h => ht ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht' (pow_ne_zero 2 (nz M' (by omega) (by omega))))
      (pow_ne_zero 4 h2)) ?_
    rw [e5]; push_cast; linear_combination e3Impl
  set S := Wᵀ * J (Fin g) ℤ with hS
  have s1 : ∀ a : LtImpl g, ((a ⬝ᵥ S *ᵥ a : ℤ) : ZMod l) = 0 := fun a => by
    rw [← key a, aevalIdentity_2, hS, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s2 : S - Sᵀ = (2 * j) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) := by
    have : N₀ᵀ * J (Fin g) ℤ = -(J (Fin g) ℤ * N₀) := eq_neg_of_add_eq_zero_left hspImpl
    simp only [hS, hW, transpose_mul, transpose_transpose, J_transpose, transpose_sub, transpose_smul, sub_mul,
      smul_mul_assoc, neg_mul, mul_neg, neg_neg, transpose_neg, this]
    module
  have s3Impl : matrixZMod l S = 0 := by
    ext i i'
    have a1 := s1 (Pi.single i 1)
    have a2 := s1 (Pi.single i' 1)
    have a3 := s1 (Pi.single i 1 + Pi.single i' 1)
    have a4Impl := congrArg (Int.cast : ℤ → ZMod l) (congrFun (congrFun s2 i) i')
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hN i i')] at a4Impl
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul, col_apply,
      Int.cast_add, Matrix.sub_apply, transpose_apply, Int.cast_sub] at a1 a2 a3 a4Impl
    refine mul_left_cancel₀ h2 ?_
    rw [matrixZModEqAlgebraMap, Matrix.zero_apply]
    linear_combination a3 - a1 - a2 + a4Impl
  refine ⟨-(2 * j), fun i i' => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  have s4Impl : matrixZMod l (S * J (Fin g) ℤ) = 0 := by rw [map_mul, s3Impl, zero_mul]
  rw [hS, mul_assoc, J_squared, mul_neg, mul_one, map_neg, neg_eq_zero] at s4Impl
  exact congrFun (congrFun s4Impl i') i

end SiegelModularVarieties.GaloisOrbitLemmas.R
