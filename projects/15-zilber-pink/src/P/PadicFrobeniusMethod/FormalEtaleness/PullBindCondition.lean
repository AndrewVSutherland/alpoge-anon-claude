import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.IsLocalRingPrimeRegEqLocusData
import P.PadicFrobeniusMethod.FormalEtaleness.Core
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
open IsLocalRing
variable {Λ : LtImpl l} {ν μ : Fin l → ℤ}

variable (H R) in
def PullBindCondition : Prop := ∀ (k : Type) [Field k] (_ : R →+* k) w (s s' : FlipCondition n k), SubMatrixRelEqCases H w s s' → ∃ a a' : FlipCondition n R, SubMatrixRelEqCases H w a a'
theorem Std.existsIsUnitFactorial_2 (σ : Std H) : ∃ c, 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → StdIsUnitSepData H R ∧ StdIsUnitSepKaData H R ∧ subalgebraInProof_8 H R ∧ PullBindCondition H R := by
  obtain ⟨c1, c0, h1⟩ := σ.existsIsUnitFactorial
  obtain ⟨c2, h2⟩ := ringHomEqP (H := H)
  have := (Set.Finite.of_injOn (s := {w : diagonalFMembershipDiagonal l | ∀ b, ∃ a, H.wt a = w (H.wt b)}) (f := fun w b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun _ h => h) (fun _ _ _ _ e => σ.wIdentity_14 (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)).to_subtype
  choose c3Impl h3 using fun w : {w : diagonalFMembershipDiagonal l | ∀ b, ∃ a, H.wt a = w (H.wt b)} => σ.fullEqSingle w.2
  obtain ⟨ofNatCond, h4⟩ := Finite.exists_le c3Impl
  refine ⟨c1 + c2 + ofNatCond, by omega, fun R _ u => ⟨(h1 _ (by omega) R u).1, (h1 _ (by omega) R u).2, h2 _ (by omega) R u, fun k i φ w s s' h => ?_⟩⟩
  obtain ⟨d, d', e⟩ := h3 ⟨w, existsSubmoduleMatrixImp h.mon h.inv⟩ _ ((h4 _).trans (le_add_self : ofNatCond ≤ c1 + c2 + ofNatCond))
  exact ⟨_, _, e ⟨k, i, map_natCast φ _ ▸ u.map φ, s, s', h⟩ R _ u.exists_right_inv.choose_spec⟩
theorem StdIsUnitSepData.subMembership (γ : StdIsUnitSepData H R) (δ : StdIsUnitSepKaData H R) (μ : subalgebraInProof_8 H R) {k : Type} [Field k] (φ : R →+* k)
    (existsIsUnitFactorial_2 : ∀ w (s s' : FlipCondition n k), SubMatrixRelEqCases H w s s' → ∃ a a' : FlipCondition n R, SubMatrixRelEqCases H w a a') {g g' : FlipCondition n k} (hm : MvPolynomialIsHomogeneousCondition H.L g)
    (e : g * g' = 1) (p : g' ∈ intermediateFieldAlgebraicClosure H k Λ) (p' : g' ∈ intermediateFieldAlgebraicClosure H k (Λ : Set _)ᶜ) : ∃ w a a', SubMatrixRelEqCases H w a a' ∧ φ.mapMatrix a' * g ∈ G H Λ ⊤ := by
  have γ' := γ.map φ
  obtain ⟨u, u1, v, v1, w, h1⟩ := γ'.mvPolynomialMembership_22 (fun f a b k z => map_intCast φ _ ▸ (μ f a b k z).map φ) (Decompositions.baseElim γ.hasFDerivAtIdentity) hm e p p'
  obtain ⟨u', primrecGtUnpair, wittVector, -⟩ := γ'.mulEqOne (gMembership_2 u1)
  obtain ⟨r, -, r2, -⟩ := γ'.mulEqOne (gMembership_2 v1)
  choose b hb using γ.hasFDerivAtIdentity.base.1
  choose a ha using fun j => Decompositions.valueNeZero_27 (Decompositions.mulEqOne_6 (Decompositions.mulEqOne_6 wittVector e) r2) (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v) (a j) (b j) * z j = 1 := ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (gMembership_2 v1) (gMembership (Decompositions.logBoundMemSubring z))
  obtain ⟨t, t2, t3Impl, -⟩ := γ'.mulEqOne t1
  have h2 : ProjectiveVarietiesCondition H w _ := h1.mul (Decompositions.reflInProof (Decompositions.logBoundMemSubring z))
  have e2 := Decompositions.mulEqOne_6 (Decompositions.mulEqOne_6 wittVector e) t3Impl
  have prodEqMul := ((γ'.submoduleBound_2 (gMembership_2 u1)).1.mul hm).mul (γ'.submoduleBound_2 t1).1
  rw [← mul_assoc (u * g)] at e2 prodEqMul
  have e3Impl := mul_eq_one_comm.1 e2
  have s : SubMatrixRelEqCases H w _ _ := ⟨e2, prodEqMul, h2, fun i j c p q => by
    have j0Impl : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c) (p.trans (hb c).symm) j0Impl
    obtain rfl : a c = i := by_contra fun f => ha c (h1.scalarColumnImage j0Impl q _ f)
    rw [Decompositions.logBound_4, mul_diagonal, p, Decompositions.singleIdentity_13, hz]⟩
  obtain ⟨d, d', s'⟩ := existsIsUnitFactorial_2 w _ _ s
  refine ⟨w, d, d', s', (SubMatrixRelEqCases.toPIdentity (δ.map φ) (existsSubmoduleMatrixImp h2 e2) s (s'.map φ)).2 ▸ ?_⟩
  have mvPolynomialIff : ∀ {a}, a ∈ G H Λ ⊤ → a ∈ intermediateFieldAlgebraicClosure H k Λ := fun a _ b => submoduleMembership_10 (γ'.submoduleBound_2 a).2 b (Decompositions.addMemMvPolynomialMem Λ)
  have := mul_mem (mulMemTop (δ.map φ) (prodEqMul.fderivIdentity e2) e3Impl (h2.fderivIdentity e2) (existsSubmoduleMatrixImp (h2.fderivIdentity e2) e3Impl) (fun b f => by
    obtain ⟨a, ha⟩ := Decompositions.valueNeZero_27 e3Impl b
    exact not_not.1 (mt (h2.fderivIdentity e2 a b) ha) ▸ by_contra fun z => ha (mulIff_4.1 (mul_mem (mvPolynomialIff t2) (mul_mem p (mvPolynomialIff primrecGtUnpair))) a b z f)) primrecGtUnpair) t2
  rwa [mul_assoc (u * g), mul_assoc, mul_assoc (u * g), t3Impl, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 wittVector, one_mul] at this
theorem submoduleZModEqAlg {X : Type} (r : Setoid X) {L F : Set X} (f : F.Finite) (h : ∀ x ∈ L, ∃ y ∈ F, r x y) :
    ∃ s : Finset X, ↑s ⊆ L ∧ ∀ x ∈ L, ∃! y, y ∈ s ∧ r x y := by
  obtain ⟨s, s1, s2⟩ := (Set.surjOn_image (Quotient.mk r) L).exists_bijOn_subset
  have := (s2.finite_iff_finite.2 ((f.image (Quotient.mk r)).subset (by
    rintro _ ⟨x, a, rfl⟩; exact (h x a).imp fun y b => ⟨b.1, (Quotient.sound b.2).symm⟩)))
  lift s to Finset X using this
  exact ⟨s, s1, fun x a => let ⟨y, b, c⟩ := s2.surjOn ⟨x, a, rfl⟩
    ⟨y, ⟨b, Quotient.exact c.symm⟩, fun z d => s2.injOn d.1 b ((Quotient.sound d.2).symm.trans c.symm)⟩⟩
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : IsLocalRingPrimeRegEqLocusData p φ)
include w
theorem IsLocalRingPrimeRegEqLocusData.mvPolynomialIdentity {m : ℕ} (h : p.Coprime m) : IsUnit (m : R) := by
  obtain ⟨a, b, e⟩ := Nat.Coprime.cast (R := ResidueField R) h
  refine isUnit_of_map_unit (residue R) _ (IsUnit.of_mul_eq_one_right b ?_)
  rwa [← map_natCast (residue R) p, w.finrankBound.2 dvd_rfl, mul_zero, zero_add, ← map_natCast (residue R)] at e
theorem IsLocalRingPrimeRegEqLocusData.zMod_3 (j : ℕ) (a : R) (h : (p : R) ^ j ∣ φ a - a) : ∃ z < p ^ j, (p : R) ^ j ∣ a - z := by
  have := Fact.mk w.hp
  have := (CharP.charP_iff_prime_eq_zero w.hp).2 ((map_natCast (residue R) p).symm.trans (w.finrankBound.2 dvd_rfl))
  induction j generalizing a with
  | zero => exact ⟨0, Nat.one_pos, by rw [pow_zero]; exact one_dvd _⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := (bot_le : ⊥ ≤ (ZMod.castHom (dvd_refl p) (ResidueField R)).fieldRange) ((Subfield.mem_bot_iff_pow_eq_self _ p (x := residue R a)).2 (by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, ← sub_sub_sub_cancel_left _ _ (φ a)]
      exact w.finrankBound.2 (dvd_sub ((dvd_pow_self _ j.succ_ne_zero).trans h) (Ideal.mem_span_singleton.1 (w.fr a)))))
    obtain ⟨b, hb⟩ := w.finrankBound.1 (show residue R (a - t.val) = 0 by
      rw [map_sub, map_natCast, ← ht, ← map_natCast (ZMod.castHom (dvd_refl p) (ResidueField R)), ZMod.natCast_zmod_val]; exact sub_self _)
    obtain rfl := sub_eq_iff_eq_add.1 hb
    obtain ⟨d, hd⟩ := h
    obtain ⟨z, z1Impl, y, z2Impl⟩ := ih b ⟨d, w.reg.left (by
      simp only [map_add, map_mul, map_natCast] at hd ⊢; linear_combination hd)⟩
    exact ⟨t.val + p * z, by have := t.val_lt; rw [pow_succ]; nlinarith, y, by push_cast; linear_combination p * z2Impl⟩
end
theorem impCoprimeFactorialOfLt (elimBound : PadicFrobenius.SubringCountableCondition) : PadicEtaleCharts.ValuationSubringIsHomogeneous := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.existsIsUnitFactorial_2
  refine (sourceInProof_2.isDedekindDomainNeIsIntegral elimBound s c).imp fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := elimBoundIdeal elimBound e
  have γ := (hc e.W (w.mvPolynomialIdentity (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 primrecGtUnpair => ?_, submoduleZModEqAlg ⟨fun x x' => ∃ g : FlipCondition e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      PadicEtaleCharts.sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z z1Impl y z2Impl using fun a b => w.zMod_3 (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.toRingHomSubtype a b - g a b)
    obtain ⟨g', -, -, continuousLinearMapInProof⟩ := γ.mulEqOne g1
    have valuationLePow : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.hasFDerivAtIdentity.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * PadicEtaleCharts.sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [PadicEtaleCharts.sumSubDistribSubEqAddNegGt, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, hvImpl⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (PadicEtaleCharts.sumSubDistribSubEqAddNegGt p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.finrankBound.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (valuationLePow k)).1, fun k => (abs_le.1 (valuationLePow k)).2⟩, fun a b => ⟨z a b, z1Impl a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [hvImpl, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', continuousLinearMapInProof, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (z2Impl a b)))
  exact co e.W (.id _) e.toRingHomSubtype N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (primrecGtUnpair a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)

end PureShimura.ChevalleyGroups
