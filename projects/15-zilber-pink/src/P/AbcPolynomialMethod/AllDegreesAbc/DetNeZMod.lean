import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition
import P.AbcPolynomialMethod.AllDegreesAbc.LogNonneg
import P.AbcPolynomialMethod.NullSpaceVanishing.HkOneLeCast

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ConstantTuple ConstantTuple.ContainsSpecialLinearNumberField

namespace OneMonomialZeroTheory
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem mulEqEval {L : Type} (v : elimInr fun _ : L => m + 1) : natDegreeBound p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [natDegreeBound]
  field_simp
  ring

theorem inlInrEqDep_2 (a : ProjectiveVarietiesCondition fun _ : ArithmeticCarrier ι φ s => m + 1) :
    asIdealEqP p (inlInr_3 (m + 1) k τ) a * (p : ℝ) ^ m = depInProof_3 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP, depInProof_3]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, depInProof_3, depInProof_3, depInProof_3, map_add, Nat.cast_add]
  | single v c =>
    have e : inlInr_3 (m + 1) k τ v.1.1 = inlInr_14 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [inlInr_3, inlInr_14]
    rw [SigDepTheory.finsuppEqMul, depInProof_3, Finsupp.weight_single, mul_assoc, mul_assoc, mulEqEval, e, smul_eq_mul]
    push_cast
    rfl

theorem addIffInlInr {N : ℕ} {F : idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1} :
    F ∈ submoduleInProof_141 p K (m + 1) k τ N ↔ F ∈ submoduleDep p _ K (inlInr_3 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show depInProof_3 p (m + 1) k τ a ≤ N ↔ asIdealEqP p _ a ≤ _
  rw [le_div_iff₀ hp, inlInrEqDep_2, Nat.cast_le]

theorem succPosMemAdd {N : ℕ} {T : idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1} (h : T ∈ submoduleInProof_111 p K (m + 1) k τ N) :
    pNeTotalDegree K (m + 1) m.succ_pos T ∈ submoduleInProof_141 p K (m + 1) k τ N := by
  classical
  have key := (WittVectorDegrees.mvPolynomialInProof_14 K fun v : elimInr (fun _ : ArithmeticCarrier ι φ s => m + 1) =>
      ((inlInr_14 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).mvPolynomialEqAlgebraMap_2 (WittVectorDegrees.mvPolynomialMembership _)
    (fun v => ((inlInr_14 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => pNeTotalDegree K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [pNeTotalDegree, aeval_X]
      split_ifs
      · exact WittVectorDegrees.monotoneMvPolynomial _ (Int.natCast_nonneg _) (WittVectorDegrees.MulCompatibleAddSubgroups.one _)
      · exact WittVectorDegrees.mvPolynomialMembership_2 _ v)
    fun a ha => by rw [WittVectorDegrees.finsuppIdentity_2]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => pNeTotalDegree K (m + 1) m.succ_pos (X v)) T = pNeTotalDegree K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WittVectorDegrees.mvPolynomialIffSupport.1 (e ▸ key) a ha
  rw [WittVectorDegrees.finsuppIdentity_2] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def detNeZMod (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem aevalIdentityMemMul {x : ℝ} {B : idealMvPowerSeries K fun _ : κ => m + 1} (h : B ∈ submoduleDep_3 p _ K 1 1 ⊓ submoduleDep p _ K 1 x) :
    ev K _ (fun i => aevalIdentity p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * aevalIdentity p (fun _ : κ ⊕ κ => m + 1) K (.inr i)) B ∈
      submoduleDep_3 p _ K (valuationLtOne_2 (detNeZMod κ)) 1 ⊓ submoduleDep p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨ContainsSpecialLinearNumberField.tensorProductMemAdjoin _ fun a ha => ?_, SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, WittVectorDegrees.AnalyticAtCondition (depInProof_10 (fun _ : κ ⊕ κ => m + 1) K (m + 1) (detNeZMod κ) (0 : Pt p _ K))
        (if y ∈ detNeZMod κ then -1 else 0) m (aevalIdentity p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := depMembership_9 (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (detNeZMod κ) (0 : Pt p _ K) y
        (Nat.lt_succ_self m)
      simpa [Pt.map] using this
    have h1 := SigDepTheory.depMemSubmoduleDep_5 (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).of_eqImpl (by simp [detNeZMod])) a
    rw [depEqAlgHom, AlgHom.id_apply] at h1
    exact depIffSupport_3.2 fun b hb => (depIffSupport_3.1 h.1 a ha).trans (depIffSupport_3.1 h1 b hb)
  · exact ((depMembership_3 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (depMembership_3 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).of_eqImpl (by simp)

theorem aevalAevalEqEvalEval {b : Pt p κ (idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1)}
    {r : Pt p (ArithmeticCarrier_3 κ φ s) (idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ submoduleInProof_141 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = aevalIff_5 ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ submoduleInProof_111 p K (m + 1) k τ (e i * p ^ j))
    (a : ProjectiveVarietiesCondition fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1) (a' : ProjectiveVarietiesCondition fun _ : ArithmeticCarrier_3 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (pNeTotalDegree K (m + 1) m.succ_pos).toRingHom (r (.inl i))) (monomial a 1) =
        pNeTotalDegree K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ submoduleInProof_111 p K (m + 1) k τ N ∧ asIdealEqP p 1 a' = asIdealEqP p (valuationLtOne_2 (detNeZMod κ)) a ∧
      (N : ℝ) ≤ c * asIdealEqP p 1 a * (p : ℝ) ^ m ∧
      β ∈ submoduleDep p _ K (inlInr_3 (m + 1) k τ) (m * asIdealEqP p 1 a) ∧ β ∈ submoduleDep p _ K 1 (m * asIdealEqP p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : ArithmeticCarrier ι φ s → ℝ) {x : ℝ}, 0 ≤ x → (1 : idealMvPowerSeries K fun _ : ArithmeticCarrier ι φ s => m + 1) ∈ submoduleDep p _ K ω x :=
    fun ω x hx => depBound_3 hx (by simpa using powMemDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : ArithmeticCarrier_3 κ φ s => m + 1) r (monomial 0 1) ∈ submoduleInProof_111 p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v => (Finsupp.single v 1 : ProjectiveVarietiesCondition fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [asIdealEqP], by simp [asIdealEqP], one _ (by simp [asIdealEqP]), one _ (by simp [asIdealEqP])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, e3Impl, e4, e5, e6⟩ := hx
    obtain ⟨N', β', a'', f1, f2, f3Impl, f4, f5, pairIdentity_2⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, hvImpl, rfl⟩ := supportEqAdd hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 hvImpl))
    · rw [mLeAdd, mLeAdd, e3Impl, f3Impl]
    · rw [mLeAdd, Nat.cast_add]
      linarith
    · rw [mLeAdd, mul_add]
      exact mulMemDep e5 f5
    · rw [mLeAdd, mul_add]
      exact mulMemDep e6 pairIdentity_2
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := mulEqEval (p := p) v
    have h0 := (valuePos_16 (p := p) v).le
    simp only [SigDepTheory.finsuppEqMul v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : idealMvPowerSeries K fun _ : κ ⊕ κ => m + 1) = X v from rfl, depEqCoeff]
    generalize hvImpl : natDegreeBound p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := addIffInlInr.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [asIdealEqP, valuationLtOne_2, detNeZMod],
        by rw [Nat.cast_zero]; positivity, h1,
        depIffSupport.2 fun z hz => le_trans (le_of_eq ?_) (depIffSupport.1 h1 z hz)⟩
      simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : elimInr fun _ : ArithmeticCarrier_3 κ φ s => m + 1, w.1 = (.inl i, j) := ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have vAddRingChar : ev K (fun _ : ArithmeticCarrier_3 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) = (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : idealMvPowerSeries K fun _ : ArithmeticCarrier_3 κ φ s => m + 1) = X w from rfl, depEqCoeff, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [vAddRingChar, mul_one]; rfl, vAddRingChar ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [SigDepTheory.finsuppEqMul, ← hvImpl]
        simp [valuationLtOne_2, detNeZMod, natDegreeBound, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end OneMonomialZeroTheory
open OneMonomialZeroTheory

theorem powPosCastPos_4 (hH : PrimeSubmoduleCondition) (hΦ : PrimeRestrictSupportCondition) (hB : PrimeWittVectorCondition_5) (hP : MvPolynomialPrimeCondition_6) (hR : MvPolynomialPrimeCondition_8) : MvPolynomialPrimeCondition_11 := by
  classical
  intro ι κ φ _ _ _ n s k hn ofNatCond τ ρ u p _ hτ hρ
  rintro _ ⟨B, hMatrixBound_2, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι φ (m + 1) s k hn τ p (ResidueGeometry.PrimeFieldClosure p)
  have hAddIdentity_83 := fun l => CardMvPolynomialCondition_3.powLePowRightLeTransLe (m + 1) k τ l (hτ l).2
  obtain ⟨dA, hHasFDerivAtContinuousLinear⟩ := (hΦ ι φ (m + 1) s k hn τ p (ResidueGeometry.PrimeFieldClosure p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (depIffSupport.2 fun a ha => (supportIdentitySumLeSumLe (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (hAddIdentity_83 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (depIffSupport.1 hA a ha) (Nat.cast_nonneg _))
        simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := aevalAevalEqEvalEval (r := subfieldInProof_16 (s := s) p (m + 1) k τ ρ u) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (CardMvPolynomialCondition_3.totalDegreeBound_10 _ (ρ i) _ hAddIdentity_83).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i => hB ι φ (m + 1) s k τ p (ResidueGeometry.PrimeFieldClosure p) (supportSup (zilberPinkHeightsIdentity (m + 1) k τ) (ρ i))) (hR ι κ φ (m + 1) s k τ ρ u p)
  have phi := hP ι κ φ (m + 1) s k hn τ ρ u p
  have logBound : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ arithmeticInProof_29 (m + 1) k := by
    have finrankEqSubmodule : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := finrankEqSubmodule 4 (by norm_num)
    have h3 := finrankEqSubmodule 3 (by norm_num)
    have h4 := finrankEqSubmodule 1 (by norm_num)
    rw [arithmeticInProof_29, mvPolynomialSupport]
    nlinarith
  have factorialBound : 2 * k ≤ traceEqMul k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [traceEqMul]
    omega
  generalize aevalIdentityInl_3 (s := s) (φ := φ) p (ResidueGeometry.PrimeFieldClosure p) (m + 1) k τ = Φ at dA hHasFDerivAtContinuousLinear phi ⊢
  generalize hz : (Sum.elim (fun i => wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) (m + 1)
    (supportSup (zilberPinkHeightsIdentity (m + 1) k τ) (ρ i))) fun i => WittVector.map (pNeTotalDegree (ResidueGeometry.PrimeFieldClosure p) (m + 1) m.succ_pos).toRingHom
      (subfieldInProof_16 (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ (ev (ResidueGeometry.PrimeFieldClosure p) _ (subfieldInProof_49 p (m + 1) ρ) B) = ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (ResidueGeometry.PrimeFieldClosure p) _ (fun i => aevalIdentity p (fun _ : κ ⊕ κ => m + 1) (ResidueGeometry.PrimeFieldClosure p) (.inl i) *
        aevalIdentity p (fun _ : κ ⊕ κ => m + 1) (ResidueGeometry.PrimeFieldClosure p) (.inr i)) B) := by
    rw [subfieldIdentity, subfieldIdentity]
    refine DFunLike.congr_fun (evalIdentity_5 fun i => ?_) B
    have t := fun y => wittVectorIdentity_2 (K := ResidueGeometry.PrimeFieldClosure p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (inrInl_8 p (ResidueGeometry.PrimeFieldClosure p) (m + 1)) (hom (s := s) (zilberPinkHeightsIdentity (m + 1) k τ) (supportSup (zilberPinkHeightsIdentity (m + 1) k τ) (ρ i)) (ρ i))) :=
      WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [Pt.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticCarrier ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ submoduleDep p _ _ (inlInr_3 (m + 1) k τ) (arithmeticInProof_29 (m + 1) k) ∧ supportMonomial_2 p _ (m + 1) k hn τ (arithmeticInProof_29 (m + 1) k) (X * Φ A) ∈
        submoduleInProof_15 p _ (m + 1) (traceEqMul k) (subfieldInProof_16 (s := s) p (m + 1) k τ ρ u) * submoduleDep p _ _ 1 (2 * (arithmeticInProof_29 (m + 1) k : ℝ)) :=
    ⟨(submoduleDep p _ _ (inlInr_3 (m + 1) k τ) (arithmeticInProof_29 (m + 1) k) ⊓ (submoduleInProof_15 p _ (m + 1) (traceEqMul k) (subfieldInProof_16 (s := s) p (m + 1) k τ ρ u) *
      submoduleDep p _ _ 1 (2 * (arithmeticInProof_29 (m + 1) k : ℝ))).comap ({
        toFun := supportMonomial_2 p _ (m + 1) k hn τ (arithmeticInProof_29 (m + 1) k)
        map_add' := fun F G => (law _ 0 F G).2.2.1
        map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[ResidueGeometry.PrimeFieldClosure p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZImpl, e]
  refine ContainsSpecialLinearNumberField.tensorProductMemAdjoin _ fun a ha => ?_
  have lo := depIffSupport_3.1 (aevalIdentityMemMul hMatrixBound_2).1 a ha
  have hi := depIffSupport.1 (aevalIdentityMemMul hMatrixBound_2).2 a ha
  obtain ⟨N, β, a', e1, e2, e3Impl, e4, e5, e6⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have mvPolynomialInProof : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 e4).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have n2Impl := mul_le_mul_of_nonneg_left hi m0
  have scInProof_2 := (Nat.cast_le (α := ℝ)).2 logBound
  have q1Impl : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have q2Impl : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 n2Impl scInProof_2 dA hHasFDerivAtContinuousLinear hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * arithmeticInProof_29 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ arithmeticInProof_29 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have toNNRealSubmodule : (N' : ℝ) / (p : ℝ) ^ m = arithmeticInProof_29 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w1Impl := succPosMemAdd e2
  have w2Impl : β * Φ A ∈ submoduleDep p _ _ (inlInr_3 (m + 1) k τ) (N' / (p : ℝ) ^ m) := depBound_3 (by linarith) (mulMemDep e5 dA)
  rw [hZImpl, e1, mul_assoc]
  refine ⟨depBound_3 (by linarith) (mulMemDep (addIffInlInr.1 w1Impl) w2Impl), ?_⟩
  rw [supportMonomial_2, Nat.add_sub_cancel, hN', (law N N' _ _).1 w1Impl (addIffInlInr.2 w2Impl), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨depIffSupport_3.2 fun x hx => ?_, depIffSupport.2 fun x hx => ?_⟩, rfl⟩
    (depBound_3 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mulMemDep e6 hHasFDerivAtContinuousLinear)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), e3Impl]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), e3Impl]
    refine ((supportIdentitySumLeSumLe (fun l => ?_) a).trans hi).trans (by exact_mod_cast factorialBound)
    unfold valuationLtOne_2
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith

theorem phiInProof_3 : ArithmeticCondition_230 := fun hH hΦ hB _ hP hR => powPosCastPos_4 hH hΦ hB hP hR

end Arithmetic.E.ConstantHAbcStatementCondition
