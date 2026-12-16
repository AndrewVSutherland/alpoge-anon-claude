module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CorollariesLogCotangentCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.NNeAddSubgroup

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial LogForms

namespace CorollariesLogCotangentCondition_18
variable (S : UltrafilterTendstoTendstoCharZero) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

abbrev AevalIdentityCondition_3 (S : UltrafilterTendstoTendstoCharZero) : Type :=
  (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) × MvPolynomial (Fin (S.r + 1)) S.k

def AlgHomCondition (n : ℤ) (Φ : Set (AevalIdentityCondition_3 S)) : Prop :=
  ∀ (M : Type) [Field M] [Algebra S.k M] (p : S.G.Point M) (x : Fin (S.r + 1) → M), p.SrcCompatAevalIffTgtData x →
    (∃ φ ∈ Φ, aeval x φ.2 ≠ 0) ∧ ∀ φ ∈ Φ, aeval x φ.2 ≠ 0 → (n • p).SrcCompatAevalIffTgtData fun l => aeval x (φ.1 l)

def bindElim (Φ Ψ : Set (AevalIdentityCondition_3 S)) : Set (AevalIdentityCondition_3 S) :=
  {χ | ∃ φ ∈ Φ, ∃ ψ ∈ Ψ, ∃ j l, χ = (fun l' => bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l'),
    φ.2 * ψ.2 * bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l))}

private theorem aevalIdentity_726 {M : Type} [Field M] [Algebra S.k M] (x : Fin (S.r + 1) → M)
    (f g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) (q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval x (bind₁ (Sum.elim f g) q) = aeval (Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l)) q := by
  have h : (fun i => aeval x (Sum.elim f g i)) = Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l) := by
    funext i
    cases i <;> rfl
  rw [aeval_bind₁, h]

theorem bindElim_2 {n m : ℤ} {Φ Ψ : Set (AevalIdentityCondition_3 S)} (hΦ : AlgHomCondition S n Φ) (hΨ : AlgHomCondition S m Ψ) :
    AlgHomCondition S (n - m) (bindElim S Φ Ψ) := by
  intro M _ _ p x hx
  obtain ⟨⟨φ, hφ, hConstantCoeffEqZero⟩, castAddCard_2⟩ := hΦ M p x hx
  obtain ⟨⟨ψ, hψ, finsuppSingle_54⟩, hPowEqBy_98⟩ := hΨ M p x hx
  refine ⟨?_, ?_⟩
  · obtain ⟨j, l, hjl⟩ := S.G.complete M _ _ _ _ (castAddCard_2 φ hφ hConstantCoeffEqZero) (hPowEqBy_98 ψ hψ finsuppSingle_54)
    refine ⟨_, ⟨φ, hφ, ψ, hψ, j, l, rfl⟩, ?_⟩
    simp only [map_mul, aevalIdentity_726]
    exact mul_ne_zero (mul_ne_zero hConstantCoeffEqZero finsuppSingle_54) hjl
  · rintro _ ⟨φ', hφ', ψ', hψ', j, l, rfl⟩ h0
    simp only [map_mul, aevalIdentity_726] at h0
    have h1 := S.G.sound M _ _ _ _ (castAddCard_2 φ' hφ' (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
      (hPowEqBy_98 ψ' hψ' (right_ne_zero_of_mul (left_ne_zero_of_mul h0))) j l (right_ne_zero_of_mul h0)
    simp only [sub_zsmul, ← sub_eq_add_neg, aevalIdentity_726]
    exact h1

theorem homogeneousGt : AlgHomCondition S 1 {((fun l => X l), 1)} := by
  intro M _ _ p x hx
  refine ⟨⟨_, rfl, by simp⟩, ?_⟩
  rintro _ rfl -
  simpa using hx

theorem existsBindElimSubSelf (n : ℤ) : ∃ Φ, AlgHomCondition S n Φ := by
  have h1 := homogeneousGt S
  have h0 := bindElim_2 S h1 h1
  rw [sub_self] at h0
  have hm := bindElim_2 S h0 h1
  rw [zero_sub] at hm
  induction n using Int.induction_on with
  | zero => exact ⟨_, h0⟩
  | succ i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    have h := bindElim_2 S hΦ hm
    rw [sub_neg_eq_add] at h
    exact ⟨_, h⟩
  | pred i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    exact ⟨_, bindElim_2 S hΦ h1⟩

private theorem aevalIff_19 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.Point M}
    {x y : Fin (S.r + 1) → M} (hx : P.SrcCompatAevalIffTgtData x) (hy : P.SrcCompatAevalIffTgtData y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.existsAlgebraMapRange hy
  rw [CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem aevalEqZero_68 {A : Set (S.G.Point S.E)} {P : S.G.Point K} (hA : S.MvPolynomialIsHomogeneousCondition_8 A P)
    {ξ : Fin (S.r + 1) → K} {b : Fin (S.r + 1)} (hξ : P.SrcCompatAevalIffTgtData ξ) (hb : ξ b = 1) (Q : MvPolynomial (Fin (S.r + 1)) S.E)
    (hQ : ∀ p ∈ A, ∀ x, p.SrcCompatAevalIffTgtData x → x b = 1 → aeval x Q = 0) : aeval ξ Q = 0 := by
  obtain ⟨q, hq, logHeightLeFinrank⟩ := aevalIdentity_35 Q b Q.totalDegree le_rfl
  have hMvPolynomialIdentity_19 := (isHomogeneous_X S.E b).mul hq
  have h := hA _ _ hMvPolynomialIdentity_19 fun p hp => by
    by_cases h0 : p.1.rep b = 0
    · simp [h0]
    · have hx := (Point.repInProof p).smul (inv_ne_zero h0)
      have hxb : ((p.1.rep b)⁻¹ • p.1.rep) b = 1 := by simp [h0]
      rw [aevalIff_19 S (Point.repInProof p) hx hMvPolynomialIdentity_19, map_mul, logHeightLeFinrank S.E _ hxb, hQ p hp _ hx hxb, mul_zero]
  rw [aevalIff_19 S (Point.repInProof P) hξ hMvPolynomialIdentity_19, map_mul, logHeightLeFinrank K ξ hb, aeval_X, hb, one_mul] at h
  exact h

theorem pointHomogeneous_2 {A : Set (S.G.Point S.E)} {P : S.G.Point K} (hA : S.MvPolynomialIsHomogeneousCondition_8 A P) (n : ℤ) :
    S.MvPolynomialIsHomogeneousCondition_8 ((n • ·) '' A) (n • P) := by
  intro q e hq hvan
  obtain ⟨Φ, hΦ⟩ := existsBindElimSubSelf S n
  obtain ⟨o, ξ, ho, hξ⟩ := Point.existsPointSmul S.homogeneous P
  obtain ⟨⟨φ, hφ, hConstantCoeffEqZero⟩, hHomogeneous_23⟩ := hΦ K P ξ hξ
  set Q : MvPolynomial (Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) φ.2 * bind₁ (fun l => map (algebraMap S.k S.E) (φ.1 l)) q with hQ
  have hValGt : ∀ {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (x : Fin (S.r + 1) → M), aeval x Q = aeval x φ.2 * aeval (fun l => aeval x (φ.1 l)) q := by
    intro M _ _ _ _ x
    simp only [hQ, map_mul, aeval_map_algebraMap, aeval_bind₁]
  have h0 : aeval ξ Q = 0 := aevalEqZero_68 S hA hξ ho.2.1 Q fun p hp x hx _ => by
    rw [hValGt]
    by_cases hg : aeval x φ.2 = 0
    · rw [hg, zero_mul]
    · have hnp := (hΦ S.E p x hx).2 φ hφ hg
      rw [(aevalIff_19 S (Point.repInProof _) hnp hq).1 (hvan _ ⟨p, hp, rfl⟩), mul_zero]
  rw [hValGt, mul_eq_zero, or_iff_right hConstantCoeffEqZero] at h0
  exact (aevalIff_19 S (Point.repInProof _) (hHomogeneous_23 φ hφ hConstantCoeffEqZero) hq).2 h0

private theorem existsAddSubgroupPoint_2 {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {P : S.G.Point K} {p : S.G.Point L} (h : P.Specialises S.E p) :
    ∃ J : AddSubgroup (S.G.Point K × S.G.Point L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises S.E q := by
  obtain ⟨b, ξ, x, homogeneousInProof_2, hpx, -, -, hs⟩ := h.exists_etaleChart S.homogeneous
  obtain ⟨φ, hφ⟩ := CharZeroMvPolynomialCondition.aevalXIdentity (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, hJImpl, hc⟩ := S.realEqCell A.val Subtype.val_injective φ
  refine ⟨J, (hJImpl P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, homogeneousInProof_2, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (hJImpl Q q).1 hQ
    exact Point.specialisesInProof A.val Subtype.val_injective φ z h1 h2

theorem constSpecialises {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {P : S.G.Point K} {p : S.G.Point L} (h : P.Specialises S.E p) (c : S.G.Point S.E) :
    (P + S.const K c).Specialises S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, hJImpl⟩ := existsAddSubgroupPoint_2 S h
  exact hJImpl _ _ (J.add_mem hP (hc c))

theorem constEqC_2 (c : S.G.Point S.E) : S.const S.E c = c :=
  (S.G.pointGtHIdentityGt S.homogeneous _ (Point.repInProof c)).ext (by simpa using Point.repInProof c)

theorem hsGeneratesLe {P : S.G.Point K} (hP : S.GeneratesInProof P) {S₀ : AddSubgroup (S.G.Point S.E)}
    (hCardIdentity_4 : S₀ ≤ S.addSubgroupPoint P) (hdivImpl : NumberFieldCondition S₀) {R : ℕ} (hR : R ≠ 0) : S₀ ≤ S.addSubgroupPoint (R • P) := by
  intro s hs
  obtain ⟨s', hs', rfl⟩ := hdivImpl R hR s hs
  obtain ⟨τ, hτ⟩ := UltrafilterTendstoTendstoCharZero.GeneratesInProof.homogeneousEqConst S hP
  rw [S.supportMatrixIff]
  intro p hp
  set b : S.addSubgroupPoint P := ⟨s', hCardIdentity_4 hs'⟩
  have hb : (b : S.G.Point S.E) = s' := rfl
  have hmapImpl : S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) (R • P) =
      R • P + S.const K (R • s') := by
    rw [map_nsmul, hτ, hb, nsmul_add, ← map_nsmul]
  rw [← S.supportMatrixIdentity (τ (.ofAdd b) : K →ₐ[S.E] K) (R • P), hmapImpl]
  have h := constSpecialises S (P := R • P) (p := p) hp (R • s')
  rwa [constEqC_2] at h

theorem mapNsmulSmulApplyEq (D : Derivation S.E K K) (P : S.G.Point K) (n : ℕ) :
    S.homogeneousRestrictScalars D (n • P) = n • S.homogeneousRestrictScalars D P := by
  funext a
  simp only [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, map_nsmul, Pi.smul_apply]

end CorollariesLogCotangentCondition_18

open CorollariesLogCotangentCondition_18 in
theorem haveICharZero_7 : CorollariesLogCotangentCondition_18 := by
  intro h1 R hR S K _ _ _ _ P hP S₀ hCardIdentity_4 hdivImpl F hF T A hA hx
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨K₀, P₀, hP₀, hmapImpl⟩ := S.generatesEqP (R • P)
  have hloc : S.supportMatrix P₀ = S.supportMatrix (R • P) := by rw [← hmapImpl, S.supportMatrixIdentity]
  have hstab : S.addSubgroupPoint P₀ = S.addSubgroupPoint (R • P) := by
    unfold UltrafilterTendstoTendstoCharZero.addSubgroupPoint
    rw [hloc]
  have hspec : (R • P).Specialises S.E P₀ := by
    rw [← hmapImpl]
    exact Point.specialisesInProof K₀.val K₀.val.toRingHom.injective (AlgHom.id S.E K₀) P₀.1.rep
      (S.G.pointGtHIdentityGt S.homogeneous _ (Point.repInProof P₀)) (Point.repInProof P₀)
  have hdenseImpl : S.MvPolynomialEvalCondition_8 P₀ ((R • ·) '' A) := by
    refine ⟨?_, fun q e hq hvan => hspec q e hq ?_⟩
    · rintro _ ⟨x, hxA, rfl⟩
      show R • x ∈ S.supportMatrix P₀
      rw [hloc]
      have h := S.specialisesInProof_6 (P := P) (p := x) (hA.1 hxA) R
      have h' : (R • P).Specialises S.E (R • x) := by simpa only [natCast_zsmul] using h
      exact h'
    · have h := pointHomogeneous_2 S hA.2 R
      simp only [natCast_zsmul] at h
      exact h q e hq hvan
  have extraInProof := h1 S K₀ P₀ hP₀ S₀ (by rw [hstab]; exact hsGeneratesLe S hP hCardIdentity_4 hdivImpl hR) hdivImpl F hF T _ hdenseImpl
    (by
      rintro _ ⟨x, hxA, rfl⟩
      refine ⟨fun τ hτ => ?_, fun O hO => ?_⟩
      · rw [one_smul]
        exact (hx x hxA).1 τ hτ
      · rw [one_smul]
        exact (hx x hxA).2 O hO)
  intro lam hlam D
  have hR0Impl : (R : K) ≠ 0 := Nat.cast_ne_zero.2 hR
  have hHomogeneous_13 : ∀ v : Fin S.ω.g → S.E,
      (∃ D₀ : Derivation S.E K₀ K₀, S.homogeneousRestrictScalars D₀ P₀ = fun a => algebraMap S.E K₀ (v a)) → ∑ a, lam a * v a = 0 := by
    rintro v hvImpl
    obtain ⟨D₁, hPowBound_73⟩ := (S.derivationIff K₀.val P₀ v).2 hvImpl
    rw [hmapImpl, mapNsmulSmulApplyEq] at hPowBound_73
    have hv' := hlam (fun a => v a / R) ⟨D₁, funext fun a => by
      have h := congrFun hPowBound_73 a
      simp only [Pi.smul_apply, nsmul_eq_mul] at h
      show S.homogeneousRestrictScalars D₁ P a = algebraMap S.E K (v a / R)
      rw [map_div₀, map_natCast, eq_div_iff hR0Impl, ← h, mul_comm]⟩
    have hValueNonneg_79 : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    simp only [mul_div_assoc', ← Finset.sum_div, div_eq_zero_iff, hValueNonneg_79, or_false] at hv'
    exact hv'
  have hD := extraInProof lam hHomogeneous_13
  have key : ∀ v ∈ Submodule.span K
      (Set.range fun (D₀ : Derivation S.E K₀ K₀) (_ : Unit) a => K₀.val (S.homogeneousRestrictScalars D₀ P₀ a)),
      ∑ a, lam a • v () a = 0 := by
    intro v hvImpl
    induction hvImpl using Submodule.span_induction with
    | mem v hvImpl =>
      obtain ⟨D₀, rfl⟩ := hvImpl
      have h := congrArg K₀.val (hD D₀)
      simp only [Algebra.smul_def, map_sum, map_mul, AlgHom.commutes, map_zero] at h ⊢
      exact h
    | zero => simp
    | add v w _ _ hvImpl hw => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hvImpl, hw, add_zero]
    | smul c v _ hvImpl =>
      have h : ∑ a, lam a • (c • v) () a = c * ∑ a, lam a • v () a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h, hvImpl, mul_zero]
  have hmem := (S.derivationIffSubmodule K₀.val (fun _ : Unit => P₀) fun _ => S.homogeneousRestrictScalars D (R • P)).1
    ⟨D, fun _ => by rw [hmapImpl]⟩
  have h : ∑ a, lam a • S.homogeneousRestrictScalars D (R • P) a = 0 := key _ hmem
  have hsplit : ∑ a, lam a • S.homogeneousRestrictScalars D (R • P) a = (R : K) * ∑ a, lam a • S.homogeneousRestrictScalars D P a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : S.homogeneousRestrictScalars D (R • P) a = (R : K) * S.homogeneousRestrictScalars D P a := by
      rw [mapNsmulSmulApplyEq, Pi.smul_apply, nsmul_eq_mul]
    rw [h2, Algebra.smul_def, Algebra.smul_def]
    ring
  rw [hsplit] at h
  exact (mul_eq_zero.1 h).resolve_left hR0Impl

end Corollaries.LogCotangent
