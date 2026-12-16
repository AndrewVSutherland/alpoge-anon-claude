module
public import P.AbcPolynomialMethod.ArtinHasseExponentials.Submodule

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ConstantCoeffEqCoeffPderivTheory
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem wittVectorEqCoeff_23 (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  nontriviality S
  haveI := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  exact WittVector.coeff_frobenius_charP p x k

theorem wittVectorEqCoeff_13 (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih, wittVectorEqCoeff_23 hp, ← pow_mul, pow_succ']

theorem coeffIdentity_22 (hp : (p : S) = 0) (i : ι → ℕ) (z : Pt p ι S) (l : ι) (k : ℕ) :
    (Pt.valuationBound_3 i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  wittVectorEqCoeff_13 hp (i l) (z l) k

theorem addIdentity_135 (i : ι → ℕ) (x y : Pt p ι S) : Pt.valuationBound_3 i (x + y) = Pt.valuationBound_3 i x + Pt.valuationBound_3 i y := by
  funext l
  simp only [Pt.valuationBound_3, Pi.add_apply, iterate_map_add]

omit [Fact p.Prime] in
theorem valueEqZero_216 {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S]
    [Algebra A S] : (p : S) = 0 := by
  simpa using congrArg (algebraMap A S) hp

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem aevalIdentityEqElimInr (v : elimInr dep) : (aevalIdentity p dep A v.1.1).coeff v.1.2 = X v := by
  exact (congrFun (WittVector.coeff_mk p _) _).trans (dif_pos v.2)

theorem depIdentity_50 (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : Pt p ι S)
    (Q : idealMvPowerSeries A dep) : ev A dep (Pt.valuationBound_3 (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  show _ = ((ev A dep z).comp (expand p)) Q
  congr 1
  refine algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, expand_X, map_pow, depEqCoeff, depEqCoeff, coeffIdentity_22 (valueEqZero_216 hp S), pow_one]

variable (p dep A) in
def mvPolynomialElimInr_10 (b : Bool) : Pt p ι (MvPolynomial (Bool × elimInr dep) A) :=
  Pt.map ((rename (Prod.mk b) : idealMvPowerSeries A dep →ₐ[A] _) : idealMvPowerSeries A dep →+* MvPolynomial (Bool × elimInr dep) A)
    (aevalIdentity p dep A)

theorem expandInProof_2 (hp : (p : A) = 0) (b : Bool) :
    Pt.map ((expand p (σ := Bool × elimInr dep) (R := A) :) : _ →+* _) (mvPolynomialElimInr_10 p dep A b) =
      Pt.valuationBound_3 (fun _ => 1) (mvPolynomialElimInr_10 p dep A b) := by
  funext l
  ext1 k
  rw [coeffIdentity_22 (valueEqZero_216 hp _), pow_one]
  simp only [Pt.map, mvPolynomialElimInr_10, WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk, RingHom.coe_coe]
  split_ifs
  · exact (congrArg (expand p) (rename_X _ _)).trans
      ((expand_X p _).trans (congrArg (· ^ p) (rename_X _ _).symm))
  · rw [map_zero, map_zero, zero_pow (Fact.out : p.Prime).ne_zero]

theorem depIdentity_62 {T : idealMvPowerSeries A dep}
    (h : ev A dep (mvPolynomialElimInr_10 p dep A false + mvPolynomialElimInr_10 p dep A true) T =
      ev A dep (mvPolynomialElimInr_10 p dep A false) T * ev A dep (mvPolynomialElimInr_10 p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : Pt p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × elimInr dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have ht : ∀ b l, WittVector.truncate (dep l) (Pt.map (ψ : _ →+* S) (mvPolynomialElimInr_10 p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, Pt.map, WittVector.map_coeff]
    change ψ (rename (Prod.mk b) ((aevalIdentity p dep A l).coeff k)) = _
    rw [aevalIdentityEqElimInr (⟨(l, k), k.2⟩ : elimInr dep)]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have h' := congrArg ψ h
  rwa [map_mul, subfieldIdentity, subfieldIdentity, subfieldIdentity, Pt.addIdentity_41, evalIdentity_5 (K := A) (ht false),
    evalIdentity_5 (K := A) (ht true), evalIdentity_5 (K := A) (z' := x + y) fun l => by
      simp only [Pi.add_apply, map_add, ht, cond_false, cond_true]] at h'

theorem expandEqT {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A}
    (h : ∀ v, pderiv v T = 0) : ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := by
    intro a ha v
    by_contra hvImpl
    have h1 : 1 ≤ a v := Nat.one_le_iff_ne_zero.2 fun h0 => hvImpl (h0 ▸ dvd_zero p)
    have e := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1), Finsupp.tsub_apply,
      Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel h1] at e
    have hc := Nat.Coprime.cast (R := A) ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hvImpl)
    rw [hp, isCoprime_zero_left] at hc
    exact mem_support_iff.1 ha (hc.mul_left_eq_zero.1 e.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  conv_rhs => rw [T.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem constantCoeffEqCoeffExpandZero (hp : (p : A) = 0) {T : idealMvPowerSeries A dep} (h : DepConstantCoeffDepData p (expand p T)) : DepConstantCoeffDepData p T where
  zero := by
    simpa only [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] using h.zero
  add := by
    refine depIdentity_62 (expand_injective (Fact.out : p.Prime).pos ?_)
    rw [map_mul, subfieldIdentity, subfieldIdentity, subfieldIdentity, Pt.addIdentity_41, expandInProof_2 hp, expandInProof_2 hp,
      ← addIdentity_135, depIdentity_50 hp, depIdentity_50 hp, depIdentity_50 hp]
    exact h.add _ _ _

theorem qEqEvalEval [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : idealMvPowerSeries A dep}
    (h : DepConstantCoeffDepData p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : idealMvPowerSeries A dep, DepConstantCoeffDepData p T' ∧ expand p T' = T := by
  obtain ⟨T', rfl⟩ := expandEqT hp fun v =>
    pderivEqZero_5 (p := p) (fun u _ => by rw [h.algebraMapIdentity_36, h1, C_0, zero_mul]) v rfl
  exact ⟨T', constantCoeffEqCoeffExpandZero hp h, rfl⟩

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ConstantCoeffEqCoeffPderivTheory
