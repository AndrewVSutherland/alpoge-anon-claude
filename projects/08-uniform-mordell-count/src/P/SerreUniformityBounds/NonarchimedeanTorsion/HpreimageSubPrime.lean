module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Module WeierstrassCurve Matrix
open scoped MatrixGroups

private def corollariesInProof_327 {R : Type} [CommRing R] (x y : Fin 2 → R) : R := x 0 * y 1 - x 1 * y 0

private lemma mulEqDet_5 {R : Type} [CommRing R] (t : R) (G : Matrix (Fin 2) (Fin 2) R)
    (x y : Fin 2 → R) :
    corollariesInProof_327 (![x 0, t * x 1] ᵥ* G) (![y 0, t * y 1] ᵥ* G) = G.det * t * corollariesInProof_327 x y := by
  simp [corollariesInProof_327, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private lemma corollariesIdentity_10 {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    corollariesInProof_327 (x + y) z = corollariesInProof_327 x z + corollariesInProof_327 y z := by
  simp [corollariesInProof_327]
  ring

private lemma corollariesIdentity_11 {R : Type} [CommRing R] (x y z : Fin 2 → R) :
    corollariesInProof_327 x (y + z) = corollariesInProof_327 x y + corollariesInProof_327 x z := by
  simp [corollariesInProof_327]
  ring

private lemma corollariesIdentity_12 {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    corollariesInProof_327 (r • x) y = r * corollariesInProof_327 x y := by
  simp [corollariesInProof_327]
  ring

private lemma corollariesIdentity_18 {R : Type} [CommRing R] (r : R) (x y : Fin 2 → R) :
    corollariesInProof_327 x (r • y) = r * corollariesInProof_327 x y := by
  simp [corollariesInProof_327]
  ring

private lemma corollariesEqZero_3 {R : Type} [CommRing R] (x : Fin 2 → R) : corollariesInProof_327 x x = 0 := by
  simp [corollariesInProof_327]
  ring

private lemma zModNeZero_46 {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ∃ b : Fin 2 → ZMod p, corollariesInProof_327 u b ≠ 0 := by
  by_cases h1 : u 1 = 0
  · have h0 : u 0 ≠ 0 := by
      intro h0
      apply hu
      funext i
      fin_cases i <;> simp [h0, h1]
    exact ⟨![0, 1], by simpa [corollariesInProof_327] using h0⟩
  · exact ⟨![1, 0], by simpa [corollariesInProof_327] using h1⟩

private lemma powIdentity_510 {p : ℕ} [Fact p.Prime] (L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hL : ∀ x, ∃ r : ZMod p, L x = r • x) (a : Fin 2 → ZMod p) (c : ZMod p) (ha : L a = c • a)
    (b : Fin 2 → ZMod p) (hb : corollariesInProof_327 a b ≠ 0) :
    corollariesInProof_327 (L a) (L b) = c ^ 2 * corollariesInProof_327 a b := by
  obtain ⟨l, hl⟩ := hL b
  obtain ⟨m, hm⟩ := hL (a + b)
  have hsum : c • a + l • b = m • a + m • b := by rw [← ha, ← hl, ← map_add, hm, smul_add]
  have h1 := congrArg (fun x => corollariesInProof_327 x b) hsum
  have h2 := congrArg (fun x => corollariesInProof_327 a x) hsum
  simp only [corollariesIdentity_10, corollariesIdentity_11, corollariesIdentity_12, corollariesIdentity_18,
    corollariesEqZero_3] at h1 h2
  have hcmImpl : c = m := mul_right_cancel₀ hb (by linear_combination h1)
  have hlm : l = m := mul_right_cancel₀ hb (by linear_combination h2)
  rw [ha, hl, corollariesIdentity_12, corollariesIdentity_18, hlm, ← hcmImpl]
  ring

private lemma existsEqOneOrSelfOfDvdDvdOfModEqZero (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n s k, CorollariesCondition_3 p n s k := by
  have h2 : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h3Impl : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have h8Impl : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  obtain ⟨s, k, hsk⟩ : ∃ s k : ℕ, p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10 := by
    rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
    · exact ⟨17, 10, Or.inr ⟨h, rfl, rfl⟩⟩
    · exact ⟨1, 2, Or.inl ⟨h, rfl, rfl⟩⟩
  unfold CorollariesCondition_3
  rcases h8Impl with h | h | h | h
  · exact ⟨7, s, k, by simp, by omega, hsk⟩
  · exact ⟨13, s, k, by simp, by omega, hsk⟩
  · exact ⟨19, s, k, by simp, by omega, hsk⟩
  · exact ⟨1, s, k, by simp, by omega, hsk⟩

private lemma isPrimitiveRoot_10 {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (ζ : AlgebraicClosure F)
    (hζ : ι ζ = ZMod.stdAddChar (1 : ZMod p)) : IsPrimitiveRoot ζ p := by
  refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
  rw [hζ]
  have hpowImpl : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p)) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hpowImpl, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [hpowImpl, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma algebraicClosureInProof_11 (F : Type) [Field F] [NumberField F] :
    Nonempty (AlgebraicClosure F →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact ⟨(IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure F) (M := ℂ)).toRingHom⟩

private lemma valueEqZero_622 {p : ℕ} (z : Fin 2 → ZMod p) : p • z = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma zModIdentity_207 {p : ℕ} {M : Type} [AddCommGroup M]
    (φ : (Fin 2 → ZMod p) →+ M) (n : ℤ) (z : Fin 2 → ZMod p) :
    n • φ z = φ ((n : ZMod p) • z) := by
  rw [← map_zsmul, Int.cast_smul_eq_zsmul]

theorem hpreimageSubPrime : CorollariesCondition_286 := by
  classical
  intro hpreimageSub_5 hTS withTopInProof_5 coeApply hpreimageSub_6 F _ _ W p K w v D T hΔ hp hPBound_4 hK hwp hpreimageSub hAlgebraMapIdentity_27 hT hInertiaEqBot
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, s₀, k, hType⟩ := existsEqOneOrSelfOfDvdDvdOfModEqZero p hp (by omega)
  obtain ⟨κ, hκ⟩ := hTS n hType.1
  obtain ⟨ρ, hρ⟩ := withTopInProof_5 p (by omega)
  obtain ⟨ι⟩ := algebraicClosureInProof_11 F
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hinj := (ι.comp (algebraMap F (AlgebraicClosure F))).injective
    have h1728 : (1728 : F) * W.Δ = 0 := by
      apply hinj
      simp only [RingHom.comp_apply, map_zero]
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    exact hΔ ((mul_eq_zero.1 h1728).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, hmodImpl, -⟩ := coeApply _ _ hc
  obtain ⟨e, f, ζ, he, -, hζ, hact⟩ := hpreimageSub_5 F W p n s₀ k κ ρ ι τ μ hΔ hPBound_4 hType hκ hρ hmodImpl
  have hprim : IsPrimitiveRoot ζ p := isPrimitiveRoot_10 p ι ζ hζ
  have isOfFinAddOrderInProof_6 : ∀ x, p • e x = 0 := fun x => by rw [← map_nsmul, valueEqZero_622, map_zero]
  obtain ⟨tMembership, haTImpl⟩ := he.2 T (by rw [← hT]; exact addOrderOf_nsmul_eq_zero T)
  have hTMembershipDistinct : tMembership ≠ 0 := by
    rintro rfl
    rw [map_zero] at haTImpl
    have h1 : addOrderOf T = 1 := by rw [← haTImpl, addOrderOf_zero]
    rw [hT] at h1
    exact hp.one_lt.ne' h1
  obtain ⟨b, hb⟩ := zModNeZero_46 tMembership hTMembershipDistinct
  have hsub : {y | ∃ σ, FixingSubgroupCondition K v σ ∧ σ ζ = y} ⊆
      (((Polynomial.nthRootsFinset 6 (1 : ZMod p)).image fun t : ZMod p => ζ ^ t.val :
        Finset (AlgebraicClosure F)) : Set (AlgebraicClosure F)) := by
    rintro y ⟨σ, hσ, rfl⟩
    obtain ⟨c, hcTImpl, hMaxEqLeMaxRight_4⟩ := hInertiaEqBot σ hσ
    obtain ⟨t, g, hDim, valuationCondition_93, -⟩ := hact σ
    let L : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := fun x => ![x 0, t * x 1] ᵥ* g.1
        map_zero' := by
          simp only [Pi.zero_apply, mul_zero]
          rw [show (![0, 0] : Fin 2 → ZMod p) = 0 by funext i; fin_cases i <;> rfl]
          exact Matrix.zero_vecMul _
        map_add' := fun x y => by
          rw [← Matrix.add_vecMul]
          congr 1
          funext i
          fin_cases i <;> simp [mul_add] }
    have hLe : ∀ x, pointsAlgebraicClosure W σ (e x) = e (L x) := valuationCondition_93
    have hL : ∀ x, ∃ r : ZMod p, L x = r • x := by
      intro x
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hAlgebraMapIdentity_27 σ hσ.1 (e x) (isOfFinAddOrderInProof_6 x))
      refine ⟨(m : ZMod p), he.1 ?_⟩
      rw [← hLe, ← hm, zModIdentity_207]
    have lamInProof_78 : L tMembership = (c : ZMod p) • tMembership := by
      apply he.1
      rw [← hLe, haTImpl, hcTImpl, ← haTImpl, zModIdentity_207]
    have hdetImpl := mulEqDet_5 t g.1 tMembership b
    rw [Matrix.SpecialLinearGroup.det_coe, one_mul] at hdetImpl
    have hdet' : corollariesInProof_327 (L tMembership) (L b) = t * corollariesInProof_327 tMembership b := hdetImpl
    rw [powIdentity_510 L hL tMembership (c : ZMod p) lamInProof_78 b hb] at hdet'
    have ht : t = (c : ZMod p) ^ 2 := (mul_right_cancel₀ hb hdet').symm
    rw [Finset.coe_image]
    refine ⟨t, ?_, hDim.symm⟩
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (by norm_num), ht, ← pow_mul]
    exact hMaxEqLeMaxRight_4
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h6Impl : (Polynomial.nthRootsFinset 6 (1 : ZMod p)).card ≤ 6 :=
    by
      unfold Polynomial.nthRootsFinset
      convert (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 6 (1 : ZMod p))
  have h2 := h1.trans (Finset.card_image_le.trans h6Impl)
  have h3 := hpreimageSub_6 F K w v D p ζ hp hK hwp hpreimageSub hprim
  calc p - 1 ≤ finrank F K * finrank ℚ F * {y | ∃ σ, FixingSubgroupCondition K v σ ∧ σ ζ = y}.ncard := h3
    _ ≤ finrank F K * finrank ℚ F * 6 := Nat.mul_le_mul_left _ h2
    _ = 6 * finrank F K * finrank ℚ F := by ring

end Corollaries
