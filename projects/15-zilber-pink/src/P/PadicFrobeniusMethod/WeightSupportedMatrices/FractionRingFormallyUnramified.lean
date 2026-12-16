import P.PadicFrobeniusMethod.WeightSupportedMatrices.DegreeEqZeroIffHasAntidiagonal
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubmoduleSystem
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.MvPowerSeriesSliceCondition
open Matrix Filter MvPowerSeries PadicFrobenius PadicFrobenius.FrobeniusMatrices

section
variable {S R : Type} [CommRing S] [CommRing R] {f : S →+* R}

theorem aevalEqZero_6 [IsDomain S] [IsDomain R] (inj : Function.Injective f) (h1 : f.FormallyUnramified) (h2 : f.FiniteType) (r : R) :
    ∃ Q : Polynomial S, Q ≠ 0 ∧ Q.eval₂ f r = 0 := by
  algebraize [f]
  haveI : FaithfulSMul S R := (faithfulSMul_iff_algebraMap_injective S R).2 inj
  letI := FractionRing.liftAlgebra S (FractionRing R)
  haveI := FractionRing.isScalarTower_liftAlgebra S (FractionRing R)
  haveI : Algebra.EssFiniteType R (FractionRing R) := .of_isLocalization _ (nonZeroDivisors R)
  haveI : Algebra.EssFiniteType S (FractionRing R) := .comp S R _
  haveI : Algebra.EssFiniteType (FractionRing S) (FractionRing R) := .of_comp S _ _
  haveI : Algebra.FormallyUnramified R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  haveI : Algebra.FormallyUnramified S (FractionRing R) := .comp S R _
  haveI : Algebra.FormallyUnramified (FractionRing S) (FractionRing R) := .of_restrictScalars S _ _
  haveI := Algebra.FormallyUnramified.isSeparable (FractionRing S) (FractionRing R)
  haveI : Algebra.IsAlgebraic S (FractionRing R) :=
    (IsFractionRing.comap_isAlgebraic_iff (K := FractionRing S)).2 inferInstance
  haveI : Algebra.IsAlgebraic S R := .tower_bot_of_injective (IsFractionRing.injective R (FractionRing R))
  exact Algebra.IsAlgebraic.isAlgebraic r

theorem coeffNeEval (hf : f.Etale) {Ω : Type} [Field Ω] (x : R →+* Ω) (r : R) :
    ∃ (P : Polynomial S) (j : ℕ), x (f (P.coeff j)) ≠ 0 ∧ x (P.eval₂ f r) = 0 := by
  have le : (x.comp f).range ≤ x.range := by rintro _ ⟨s, rfl⟩; exact ⟨f s, rfl⟩
  have e : (Subring.inclusion le).comp (x.comp f).rangeRestrict = x.rangeRestrict.comp f := rfl
  have u := (RingHom.etale_iff_formallyUnramified_and_smooth f).1 hf
  obtain ⟨Q, LatticeSubmoduleCondition, hQ⟩ := aevalEqZero_6 (f := Subring.inclusion le) (Subring.inclusion_injective le)
    (.of_comp (f := (x.comp f).rangeRestrict) (by rw [e]; exact u.1.comp (.of_surjective x.rangeRestrict_surjective)))
    (.of_comp_finiteType (f := (x.comp f).rangeRestrict) (by
      rw [e]; exact (RingHom.FiniteType.of_finitePresentation u.2.finitePresentation).comp_surjective x.rangeRestrict_surjective)) (x.rangeRestrict r)
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective _ (x.comp f).rangeRestrict_surjective Q
  rw [Polynomial.eval₂_map, e, ← Polynomial.hom_eval₂] at hQ
  refine ⟨P, _, fun z => Polynomial.leadingCoeff_ne_zero.2 LatticeSubmoduleCondition ((Polynomial.coeff_map _ _).trans (Subtype.ext z)),
    congrArg Subtype.val hQ⟩

theorem rangeIdentity_7 (hf : f.FormallyUnramified) {F M : Type} [CommRing F] [AddCommGroup M] [Module F M] (x : R →+* F) (D : R →+ M)
    (h : ∀ a b, D (a * b) = x a • D b + x b • D a) (h0 : ∀ s, D (f s) = 0) (r : R) : D r = 0 := by
  algebraize [f]
  letI : Module R M := Module.compHom M x
  letI : Module S M := Module.compHom M (x.comp f)
  haveI : IsScalarTower S R M := ⟨fun s a m => show x (f s * a) • m = x (f s) • x a • m by rw [map_mul, mul_smul]⟩
  let D' : Derivation S R M := .mk' ⟨D.toAddHom, fun s a => show D (f s * a) = x (f s) • D a by
    rw [h, h0, smul_zero, add_zero]⟩ h
  exact (D'.liftKaehlerDifferential_comp_D r).symm.trans (by rw [Subsingleton.elim (KaehlerDifferential.D S R r) 0, map_zero])

variable {ι σ : Type} {X : ι → ℝ} (hX : ∀ i, 2 ≤ X i)

theorem subringMembership_103 (hf : f.Etale) (x : ι → R →+* ℂ) (h : ∀ s, (fun i => x i (f s)) ∈ subringInProof_4 hX) (r : R) : (fun i => x i r) ∈ subringInProof_4 hX := by
  by_contra z
  choose n hn using fun c => not_forall.1 (not_exists.1 z c)
  obtain ⟨P, j, h1, h2⟩ := coeffNeEval hf ((Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)).comp (RingHom.pi fun c => x (n c))) r
  obtain ⟨c, hc⟩ := existsEval hX (fun i => (x i).comp f) h P
  have a : ∀ᶠ k in hyperfilter ℕ, ¬ x (n k) (f (P.coeff j)) = 0 := Ultrafilter.eventually_not.2 fun e => h1 (Germ.coe_eq.2 e)
  have b : ∀ᶠ k in hyperfilter ℕ, x (n k) (P.eval₂ f r) = 0 := Germ.coe_eq.1 h2
  obtain ⟨k, k1Impl, k2Impl, k3⟩ := (a.and (b.and ((eventually_ge_atTop c).filter_mono Nat.hyperfilter_le_atTop))).exists
  exact hn k (up hX k3 (hc _ _ (fun e => k1Impl (by simpa using congrArg (·.coeff j) e)) (by rwa [Polynomial.hom_eval₂] at k2Impl)))

theorem subringMembership_65 [DecidableEq σ] (hf : f.Etale) (ψ : ι → R →+* MvPowerSeries σ ℂ) (k : ℕ)
    (h : ∀ s, (fun i => ψ i (f s)) ∈ subringMvPowerSeries_5 σ (subringInProof_4 hX) k) (r : R) : (fun i => ψ i r) ∈ subringMvPowerSeries_5 σ (subringInProof_4 hX) k := by
  induction k generalizing r with
  | zero => exact fun _ e => absurd e (Nat.not_lt_zero _)
  | succ k ih =>
    replace ih := ih fun s => aMembership_19 k.le_succ (h s)
    have h0 := subringMembership_103 hX hf (fun i => constantCoeff.comp (ψ i)) fun s => h s 0 (by simp)
    intro ν e
    by_cases z : ν = 0
    · exact z ▸ h0 r
    let N : Submodule (subringInProof_4 hX) (ι → ℂ) := ⟨(subringInProof_4 hX).toAddSubmonoid, fun c _ a => mul_mem c.2 a⟩
    refine (Submodule.Quotient.mk_eq_zero N).1 (rangeIdentity_7 ((RingHom.etale_iff_formallyUnramified_and_smooth f).1 hf).1
      ((RingHom.pi fun i => constantCoeff.comp (ψ i)).codRestrict _ h0)
      (N.mkQ.toAddMonoidHom.comp ((co ν).comp (RingHom.pi ψ).toAddMonoidHom)) (fun a b => ?_)
      (fun s => (Submodule.Quotient.mk_eq_zero N).2 (h s ν e)) r)
    have := addMemF (ih a) (ih b) z (by omega)
    rw [mul_comm (co ν _), ← show RingHom.pi ψ (a * b) = (fun i => ψ i a) * fun i => ψ i b from map_mul _ a b] at this
    exact (Submodule.Quotient.eq N).2 this

theorem bMemSubring [DecidableEq σ] {k : ℕ} {a b : ι → MvPowerSeries σ ℂ} (h : a ∈ subringMvPowerSeries_5 σ (subringInProof_4 hX) k) (e : a * b = 1) :
    b ∈ subringMvPowerSeries_5 σ (subringInProof_4 hX) k := by
  induction k with
  | zero => exact fun _ e => absurd e (Nat.not_lt_zero _)
  | succ k ih =>
    have a0 := h 0 (by simp)
    have := mul_mem (monomialMembershipSumMemMem (subringMembership_31 hX a0)) (sub_mem (one_mem _) (mulMemAdd_12 (sub_mem h (monomialMembershipSumMemMem a0))
      (funext fun i => by simp [co]) (ih (aMembership_19 k.le_succ h))))
    convert this using 1
    rw [sub_mul, e, sub_sub_cancel, ← mul_assoc]
    refine funext fun i => ?_
    have : co 0 a i ≠ 0 := left_ne_zero_of_mul_eq_one (by simpa [co] using congrArg constantCoeff (congrFun e i))
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [← map_mul, inv_mul_cancel₀ this, map_one, one_mul]
end

theorem isUnitAbsLe (s : submoduleInProof_7) : TwoFamGenSymData s.H s.μ ℚ := ⟨s.hH.1.isKillingDistinct.isUnit, by norm_num, fun i => by
  have := s.hH.2.2 i
  have := (s.s.w i).2
  rw [abs_le]; omega⟩

section
variable {ι A : Type} [CommRing A] {T : Subring (ι → A)} {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l}
variable (T) in
def aInProof_2 (M : ι → FlipCondition n A) : Prop := ∀ a b, (fun i => M i a b) ∈ T
variable (T) in
def transLeExpLeExpLe (v : ι → MatrixMvPolynomialCondition n A) : Prop := ∀ a, (fun i => v i a) ∈ T
theorem sumMemT_2 {κ : Type} [Fintype κ] {u : κ → ι → A} (h : ∀ c, u c ∈ T) : (fun i => ∑ c, u c i) ∈ T := by
  convert sum_mem (t := Finset.univ) fun c _ => h c using 1
  exact funext fun i => (Finset.sum_apply _ _ _).symm
theorem aInProof_2.mul {M N : ι → FlipCondition n A} (a : aInProof_2 T M) (b : aInProof_2 T N) : aInProof_2 T fun i => M i * N i := fun x y =>
  sumMemT_2 fun c => mul_mem (a x c) (b c y)
theorem transLeExpLeExpLe.ad {v : ι → MatrixMvPolynomialCondition n A} (a : transLeExpLeExpLe T v) : aInProof_2 T fun i => ad H.L A (v i) := fun x y => by
  simp only [sumIdentity_18]
  exact sumMemT_2 fun c => mul_mem (a c) (intCast_mem T _)
theorem oneApplyExactsGt : aInProof_2 T fun _ => (1 : FlipCondition n A) := fun x y => by
  simp only [one_apply]
  split_ifs
  exacts [one_mem T, zero_mem T]
end

theorem isAlgebraicAlgebraMap_4 (q : ℚ) : IsAlgebraic ℤ (algebraMap ℚ ℂ q) :=
  ((IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)).isAlgebraic q).algebraMap

end PureShimura.PowerSeriesExpansions.MvPowerSeriesSliceCondition
