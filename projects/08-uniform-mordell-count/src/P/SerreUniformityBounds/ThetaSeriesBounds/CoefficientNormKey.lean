module
public import P.SerreUniformityBounds.ThetaSeriesBounds.CorollariesCondition2

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma cMemAddSubgroup {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) {A C : G}
    (hA : addOrderOf A = p) (hC : addOrderOf C = p) (h : A ∈ AddSubgroup.zmultiples C) :
    C ∈ AddSubgroup.zmultiples A := by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hm : ¬ (p : ℤ) ∣ m := by
    intro hd
    have h0 : m • C = 0 := by
      rw [← hC] at hd
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hd
    rw [h0, addOrderOf_zero] at hA
    exact hp.one_lt.ne hA
  have hcop : IsCoprime (p : ℤ) m :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hm
  obtain ⟨u, v, huv⟩ := hcop
  have hPowLeJ_6 : (p : ℤ) • C = 0 := by rw [natCast_zsmul, ← hC, addOrderOf_nsmul_eq_zero]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨v, ?_⟩
  calc v • m • C = (u * p + v * m) • C := by
        rw [add_smul, mul_smul, hPowLeJ_6, smul_zero, zero_add, mul_smul]
    _ = C := by rw [huv, one_smul]

private lemma icoIffAddSubgroup {G : Type} [AddCommGroup G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) {P : G} (hP : addOrderOf P = p) (x : G) :
    x ∈ (Finset.Ico 1 p).image (· • P) ↔ x ∈ AddSubgroup.zmultiples P ∧ x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ico] at hk
    refine ⟨AddSubgroup.nsmul_mem_zmultiples P k, fun h0 => ?_⟩
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hP] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  · rintro ⟨hx, h0⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 := Int.emod_nonneg m hp0.ne'
    have h2 := Int.emod_lt_of_pos m hp0
    have hmodImpl : ((m % p).toNat : ℕ) • P = m • P := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← hP, mod_addOrderOf_zsmul]
    refine Finset.mem_image.mpr ⟨(m % p).toNat, ?_, hmodImpl⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hc
    have hz : (m % p).toNat = 0 := by omega
    rw [hz, zero_smul] at hmodImpl
    exact h0 hmodImpl.symm

open Classical in
private lemma addSubgroupZmultiplesEq {K : Type} [Field K] (W : WeierstrassCurve K) {p : ℕ}
    (hp : p.Prime) {P Q : W.toAffine.Point} (hP : addOrderOf P = p) (hQ : addOrderOf Q = p)
    (h : Q ∈ AddSubgroup.zmultiples P) : icoTwoCubic W p Q = icoTwoCubic W p P := by
  classical
  have hzmImpl : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P :=
    le_antisymm (AddSubgroup.zmultiples_le_of_mem h)
      (AddSubgroup.zmultiples_le_of_mem (cMemAddSubgroup hp hQ hP h))
  have himage : (Finset.Ico 1 p).image (· • Q) = (Finset.Ico 1 p).image (· • P) := by
    ext x
    rw [icoIffAddSubgroup hp hQ, icoIffAddSubgroup hp hP, hzmImpl]
  have hinj : ∀ R : W.toAffine.Point, addOrderOf R = p →
      Set.InjOn (· • R) (Finset.Ico 1 p : Set ℕ) := by
    intro R hR k hk l hl existsDenCast
    rw [Finset.coe_Ico, Set.mem_Ico] at hk hl
    exact nsmul_injOn_Iio_addOrderOf (x := R) (by rw [hR]; exact hk.2) (by rw [hR]; exact hl.2) existsDenCast
  unfold icoTwoCubic
  congr 2
  rw [← Finset.prod_image (f := fun R => twoCubic W (R.xRep 0)) (hinj Q hQ),
    ← Finset.prod_image (f := fun R => twoCubic W (R.xRep 0)) (hinj P hP), himage]

variable {F : Type} [Field F]

open Classical in
private lemma xRepIdentity (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : AlgebraMapCarrier W) :
    (pointsAlgebraicClosure W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some h => simp [pointsAlgebraicClosure, Affine.Point.map_some]

private lemma twoCubicIdentity_2 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure F) :
    σ (twoCubic (W.baseChange (AlgebraicClosure F)) x) =
      twoCubic (W.baseChange (AlgebraicClosure F)) (σ x) := by
  simp [twoCubic, WeierstrassCurve.baseChange, map_ofNat]

private lemma baseChangeIdentity (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    σ (W.baseChange (AlgebraicClosure F)).Δ = (W.baseChange (AlgebraicClosure F)).Δ := by
  simp [WeierstrassCurve.baseChange]

open Classical in
private lemma baseChangeIdentity_2 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (p : ℕ) (P : AlgebraMapCarrier W) :
    σ (icoTwoCubic (W.baseChange (AlgebraicClosure F)) p P) =
      icoTwoCubic (W.baseChange (AlgebraicClosure F)) p (pointsAlgebraicClosure W σ P) := by
  unfold icoTwoCubic
  rw [map_div₀, map_pow, map_pow, map_prod, baseChangeIdentity]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [twoCubicIdentity_2, ← xRepIdentity, map_nsmul]

open Classical in
private lemma injectiveInProof_57 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Function.Injective (pointsAlgebraicClosure W σ) :=
  Affine.Point.map_injective _

open Classical in
theorem coefficientNormKey : NumberFieldWeierstrassCurveCondition_92 := by
  intro F _ _ W p T _ hp _ hT
  obtain ⟨hordImpl, coefficientNormInProof, permInProof_11⟩ := hT
  have key : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (icoTwoCubic _ p (T 0) + icoTwoCubic _ p (T 1)) =
          icoTwoCubic _ p (T 0) + icoTwoCubic _ p (T 1) ∧
        σ (icoTwoCubic _ p (T 0) * icoTwoCubic _ p (T 1)) =
          icoTwoCubic _ p (T 0) * icoTwoCubic _ p (T 1) := by
    intro σ
    obtain ⟨j0Impl, hj0⟩ := permInProof_11 σ 0
    obtain ⟨j1Impl, hj1⟩ := permInProof_11 σ 1
    have hValuationIdentityIdentity : ∀ i, addOrderOf (pointsAlgebraicClosure W σ (T i)) = p := fun i => by
      rw [addOrderOf_injective (pointsAlgebraicClosure W σ) (injectiveInProof_57 W σ), hordImpl]
    have h0 : σ (icoTwoCubic _ p (T 0)) = icoTwoCubic _ p (T j0Impl) := by
      rw [baseChangeIdentity_2]
      exact addSubgroupZmultiplesEq _ hp (hordImpl j0Impl) (hValuationIdentityIdentity 0) hj0
    have h1 : σ (icoTwoCubic _ p (T 1)) = icoTwoCubic _ p (T j1Impl) := by
      rw [baseChangeIdentity_2]
      exact addSubgroupZmultiplesEq _ hp (hordImpl j1Impl) (hValuationIdentityIdentity 1) hj1
    have hNeInProof : j0Impl ≠ j1Impl := by
      rintro rfl
      apply coefficientNormInProof
      have hA := cMemAddSubgroup hp (hValuationIdentityIdentity 0) (hordImpl j0Impl) hj0
      have hB : pointsAlgebraicClosure W σ (T 1) ∈ AddSubgroup.zmultiples (pointsAlgebraicClosure W σ (T 0)) :=
        AddSubgroup.zmultiples_le_of_mem hA hj1
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hB
      rw [← map_zsmul] at hm
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, injectiveInProof_57 W σ hm⟩
    have hcases : (j0Impl = 0 ∧ j1Impl = 1) ∨ (j0Impl = 1 ∧ j1Impl = 0) := by
      fin_cases j0Impl <;> fin_cases j1Impl <;> simp_all
    rw [map_add, map_mul, h0, h1]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).1
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).2
  exact ⟨x, y, hx, hy⟩

end Corollaries
