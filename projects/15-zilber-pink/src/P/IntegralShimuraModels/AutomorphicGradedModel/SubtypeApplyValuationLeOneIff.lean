import P.IntegralShimuraModels.IntegralExpansions.UnderLiftComp
import P.IntegralShimuraModels.IntegralAffineCharts.ExistsMinimalPrimesLeZariskisMainProperty

set_option autoImplicit false
noncomputable section
namespace PureShimura.GradedRingModels.subgroupInProof
open PureShimura.distLeAdd.T Matrix
variable {T : subgroupInProof} {f : T.R} {g : T.G} {A : Subgroup T.G} {m m' : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {K K' : IntermediateField ℚ ℂ}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {π' : Matrix (Fin (T.n + 1)) m'.κ ℤ} {s' : m'.κ → ℤ}
  {p : ℕ} {x : T.X} {z : T.R} {ε : T.R →+* T.F}

def AbsInvData (z : T.R) (ε : T.R →+* T.F) : Prop := z ≠ 0 ∧ ∀ j f, T.matrixInProof_16 j f → T.φ (ε f) = T.ι f / T.ι z ^ j
theorem inlEqOne (z1Impl : T.matrixInProof_16 1 z) (z0 : z ≠ 0) : ∃ ε, AbsInvData z ε := by
  let e := (Polynomial.eval₂RingHom T.ι (T.ι z)⁻¹).comp (T.gam : T.R →+* _)
  have k : ∀ j f, T.matrixInProof_16 j f → e f = T.ι f / T.ι z ^ j := fun j f h => by simp [e, gamEqMonomial h, div_eq_mul_inv]
  have r : ∀ f, e f ∈ T.φ.range := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.grImpl f
    rw [map_sum]
    exact sum_mem fun j _ => (T.rangeIff _).2 ⟨j, g j, z ^ j, a j, by have := diagonalIdentity z1Impl j; rwa [one_mul] at this, by rw [k j _ (a j), map_pow]⟩
  let q := RingEquiv.ofBijective T.φ.rangeRestrict ⟨fun _ _ h => T.φ.injective (congrArg Subtype.val h), T.φ.rangeRestrict_surjective⟩
  exact ⟨q.symm.toRingHom.comp (e.codRestrict _ r), z0, fun j f h => (congrArg Subtype.val (q.apply_symm_apply ⟨_, r f⟩)).trans (k j f h)⟩
theorem AbsInvData.mul (e : AbsInvData z ε) {a b : T.R} {t : T.F} (h : T.ι a = T.φ t * T.ι b) : ε a = t * ε b := by
  obtain ⟨j, f, g, u, v, q⟩ := (T.rangeIff _).1 ⟨t, rfl⟩
  by_cases c : g = 0
  · obtain rfl : t = 0 := by simpa [c] using q
    rw [injectiveInProof_4 (h.trans (by simp) : _ = T.ι 0), map_zero, zero_mul]
  have g0Impl := (map_ne_zero_iff _ injectiveInProof_4).2 c
  have z0 := (map_ne_zero_iff _ injectiveInProof_4).2 e.1
  have := congrArg (fun y => T.φ (ε y)) (injectiveInProof_4 (show T.ι (a * g) = T.ι (f * b) by rw [map_mul, map_mul, h, q]; field_simp))
  simp only [map_mul, e.2 j f u, e.2 j g v] at this
  refine T.φ.injective (mul_right_cancel₀ (div_ne_zero g0Impl (pow_ne_zero j z0)) ?_)
  rw [this, map_mul, q]; field_simp
theorem matrixIdentity_3 {a b : T.R} {j : ℕ} (u : T.matrixInProof_16 j a) (v : T.matrixInProof_16 j b) : ∃ t, T.φ t = T.ι a / T.ι b := (T.rangeIff _).2 ⟨j, a, b, u, v, rfl⟩
theorem valueEqZero_958 {F : Type} [Field F] (c : AlgebraicNumbersImpl →+* F) (d : Derivation ℤ F F) (a : AlgebraicNumbersImpl) : d (c a) = 0 := by
  haveI := c.charZero_iff c.injective |>.1 inferInstance
  have i := (Algebra.IsIntegral.isIntegral (R := ℚ) a).map c.toRatAlgHom
  have := (Derivation.mk' d.toLinearMap.toAddMonoidHom.toRatLinearMap d.leibniz).map_aeval (minpoly ℚ (c.toRatAlgHom a)) (c.toRatAlgHom a)
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at this
  exact this.resolve_left ((minpoly.irreducible i).separable.aeval_derivative_ne_zero (minpoly.aeval ℚ _))
theorem wMembership_28 {F Ω S S' : Type} [Field F] [Field Ω] [CommRing S] [CommRing S'] (φ : F →+* Ω) (w : ValuationSubring Ω)
    (d : Derivation ℤ F F) (f : S →+* S') (e : S' →+* F) (r : S') (q : ∀ b, φ (e b) ∈ w)
    (etaleLam : ((algebraMap S' (Localization.Away r)).comp f).Etale) (v : w.valuation (φ (e r)) = 1) (k : ∀ a, φ (d (e (f a))) ∈ w)
    (b : S') : φ (d (e b)) ∈ w := by
  have i : IsUnit (e.codRestrict (w.toSubring.comap φ) q r) := .of_mul_eq_one ⟨(e r)⁻¹, show φ _ ∈ w by
    rw [map_inv₀]; exact inv_mem' w v.not_lt⟩ (Subtype.ext (mul_inv_cancel₀ fun z : e r = 0 => by simp [z] at v))
  have := wMembership_17 etaleLam _ (IsLocalization.Away.lift r i) d (fun a => by rw [RingHom.comp_apply, IsLocalization.Away.lift_eq]; exact k a)
    (algebraMap _ _ b)
  rwa [IsLocalization.Away.lift_eq] at this

namespace AlgebraicNumbersMatrixIntermediate
theorem valuationIffSupport {L : Type} [Field L] (ψ : T.R →+* L) (W : ValuationSubring L) (h : ∀ i, ψ (m.z i) ∈ W) (c : m.κ →₀ ℕ) :
    W.valuation (ψ (m.optionEquivLeftEqZero c)) = 1 ↔ ∀ i ∈ c.support, W.valuation (ψ (m.z i)) = 1 := by
  simp only [optionEquivLeftEqZero, Finsupp.prod, map_prod, map_pow]
  rw [Finset.prod_eq_one_iff_of_le_one fun i _ => pow_le_one₀ zero_le ((W.valuation_le_one_iff _).2 (h i))]
  exact forall₂_congr fun i a => pow_eq_one_iff_of_nonneg zero_le (Finsupp.mem_support_iff.1 a)
theorem supportIff : m.Pt V x ↔ (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, ∀ i ∈ c.support, V.valuation (T.ev x (m.z i)) = 1 :=
  and_congr_right fun h => exists_congr fun c => and_congr_right fun _ => valuationIffSupport (T.ev x : T.R →+* ℂ) V h c
theorem valueEqZero_7 {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : c.support.Nonempty :=
  Finsupp.support_nonempty_iff.2 fun z => m.hDegreeEqE.1.ne' (by rw [← m.hDegreeEqE.2 c k, z, map_zero])
theorem renameEqAeval (t : ℂˣ) (x : T.X) (i : m.κ) : T.ev (t • x) (m.z i) = t * T.ev x (m.z i) := (m.z1Impl i t x).trans (by rw [pow_one])
theorem valueNeZero_12 (m : T.AlgebraicNumbersMatrixIntermediate) (x : T.X) : ∃ i, T.ev x (m.z i) ≠ 0 :=
  let ⟨_, a, b⟩ := ((m.pts _).1 ⟨x, rfl⟩).1; (valueEqZero_7 a).imp b
theorem supportIff_5 : (∃ t : ℂˣ, m.Pt V (t • x)) ↔ ∃ c ∈ m.χ, ∀ i ∈ c.support, ∀ j,
    V.valuation (T.ev x (m.z j)) ≤ V.valuation (T.ev x (m.z i)) := by
  simp only [supportIff, renameEqAeval, ← V.valuation_le_one_iff, map_mul]
  refine ⟨fun ⟨t, a, c, k, b⟩ => ⟨c, k, fun i r j => le_of_mul_le_mul_left ((a j).trans_eq (b i r).symm) (by simp [zero_lt_iff])⟩,
    fun ⟨c, k, b⟩ => ?_⟩
  obtain ⟨i, r⟩ := valueEqZero_7 k
  obtain ⟨j, n⟩ := m.valueNeZero_12 x
  have n' : T.ev x (m.z i) ≠ 0 := fun z => n (by simpa [z] using b i r j)
  exact ⟨(Units.mk0 _ n')⁻¹, fun j => by simpa using inv_mul_le_one_of_le₀ (b i r j) zero_le, c, k, fun j q => by
    simp [le_antisymm (b i r j) (b j q i), n']⟩
theorem Pt.mvPolynomialIdentity (a : m.Pt V x) {t : ℂˣ} (u : V.valuation t.1 = 1) : m.Pt V (t • x) := by
  simpa only [supportIff, renameEqAeval, ← V.valuation_le_one_iff, map_mul, u, one_mul] using a
theorem supportIffValuationLeOneIff (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) (c : m.Pt V x)
    {t : ℂˣ} (d : m'.Pt V (t • g • x)) : m'.Pt V (g • x) := by
  obtain ⟨_, k, u⟩ := (supportIff.1 c).2
  obtain ⟨i, r⟩ := valueEqZero_7 k
  obtain ⟨_, k', u'⟩ := (supportIff.1 d).2
  obtain ⟨j, r'⟩ := valueEqZero_7 k'
  have e := (V.valuation_le_one_iff _).2 (m'.xMemO (T.ev (t • g • x) : T.R →+* ℂ) V (m'.vMembership d.1) (b i))
  have e' := (V.valuation_le_one_iff _).2 (m.xMemO (T.ev x : T.R →+* ℂ) V (m.vMembership c.1) (a j))
  have v := u' j r'
  rw [RingHom.coe_coe, ← T.mvPolynomialNeAeval, T.algebraicNumbersIdentity, renameEqAeval, map_mul, u i r, mul_one] at e
  rw [RingHom.coe_coe, smulInvSmulMulIdentityEq, inv_inv] at e'
  rw [renameEqAeval] at v
  simpa using d.mvPolynomialIdentity (t := t⁻¹) (by simp [(SiegelModularVarieties.hPowIdentity_8.powEqOne_3 _ e e' v).1])
theorem subsemiringDep_7 (a : ∀ j, IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j))) (b : ∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i)))
    (c : ∀ x, m.Pt V x → m'.Pt V (g • x)) (d : ∀ x, m'.Pt V x → m.Pt V (g⁻¹ • x)) : m.subsemiringDep V m' g := by
  have k : ∀ (m m' : T.AlgebraicNumbersMatrixIntermediate) (g : T.G), (∀ i, IsIntegral (m'.A V ⊤) (T.ρ g (m.z i))) → ∀ f ∈ m.B V ⊥, T.ρ g f ∈ m'.B V ⊥ :=
    fun m m' g b f h => m'.valuationBound_12.2 ⟨fun t r => by simp [Subgroup.mem_bot.1 r], m.isIntegralElemInProof (T.ρ g : T.R →+* T.R) (m.powBoundInProof_5
      (S := (integralClosure (m'.A V ⊤) T.R).toSubring.comap (T.ρ g : T.R →+* T.R)) (fun c v => show IsIntegral _ (T.ρ g _) by
        rw [AlgEquiv.commutes]; exact isIntegral_algebraMap (x := (⟨_, m'.supportedMembership v⟩ : m'.A V ⊤))) b) (m.valuationBound_12.1 h).2⟩
  exact ⟨fun f => ⟨fun h => by simpa using k m' m g⁻¹ a _ h, k m m' g b f⟩, fun x => ⟨fun h => by simpa using d _ h, c x⟩⟩
theorem wMembership_26 {i : m.κ} (e : AbsInvData (m.z i) ε) (hc : ∀ c : AlgebraicNumbersImpl, (c : ℂ) ∈ V → T.ι (algebraMap AlgebraicNumbersImpl T.R c) ∈ w)
    (valuationBound : ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∀ a ∈ m.A V K, T.φ (ε a) ∈ w :=
  m.powBoundInProof_5 (S := w.toSubring.comap (T.φ.comp ε)) (fun c v => show T.φ (ε _) ∈ w by simpa [e.2 0 _ (matrixAlgebraMap c)] using hc c v) fun j =>
    show T.φ (ε _) ∈ w by rw [e.2 1 _ (m.z1Impl j), pow_one, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (valuationBound j) zero_le
theorem powIdentity_773 (e : AbsInvData z ε) (I : Fin (T.n + 1) → m.κ) : T.φ (ε (m.J I)) = T.ι (m.J I) / T.ι z ^ (T.k * (T.n + 1) + 1) := by
  choose t ht using fun b : Fin T.n => matrixIdentity_3 (m.z1Impl (I b.succ)) (m.z1Impl (I 0))
  have q := (m.jac I t ht).trans (by rw [integralIdentity, ← mul_assoc, mul_comm, ← map_pow, ← map_mul])
  have d := totalDegreeLeC (diagonalIdentity (m.z1Impl (I 0)) (T.k * (T.n + 1))) T.hNeInProof_2.2
  rw [one_mul] at d
  rw [e.mul q, map_mul, e.2 _ _ d, q, mul_div_assoc]

namespace ValuationCondition
variable (h : m.ValuationCondition V K π s p)
include h
theorem valuationEqOne_48 (u : m.valuationInProof V w) : ∃ c ∈ m.χ, w.valuation (T.ι (m.optionEquivLeftEqZero c)) = 1 :=
  let ⟨_, a, c, k, b⟩ := h.aevalIdentity_3; ⟨c, k, u.mvPolynomialIdentity (a := ⟨_, m.aevalMemDegree V c⟩) fun z => (aevalIdentityEqMvPolynomial a z).ne b⟩
theorem chartImpl (hc : ∀ c : AlgebraicNumbersImpl, (c : ℂ) ∈ V → T.ι (algebraMap AlgebraicNumbersImpl T.R c) ∈ w) {c : m.κ →₀ ℕ} (k : c ∈ m.χ)
    (valuationBound : ∀ i ∈ c.support, ∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z i))) : ∃ (I : Fin (T.n + 1) → m.κ) (t : Fin T.n → T.F),
      (∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) ∧ m.z (I 0) ≠ 0 ∧
      (∀ j, w.valuation (T.ι (m.z j)) ≤ w.valuation (T.ι (m.z (I 0)))) ∧ w.valuation (T.integralIdentity t) = w.valuation (T.ι (m.z (I 0))) := by
  obtain ⟨i, r⟩ := valueEqZero_7 k
  obtain ⟨j, n⟩ := m.valueNeZero_12 h.aevalIdentity_3.choose
  have v0 : w.valuation (T.ι (m.z i)) ≠ 0 := fun z => n (by
    rw [show m.z j = 0 by simpa [z] using valuationBound i r j, map_zero])
  obtain ⟨ε, e⟩ := inlEqOne (m.z1Impl i) fun z => v0 (by simp [z])
  have a := wMembership_26 (K := K) e hc (valuationBound i r)
  have le := fun b q => (w.valuation_le_one_iff _).2 (a b q)
  have ez : ∀ j, w.valuation (T.φ (ε (m.z j))) = 1 ↔ w.valuation (T.ι (m.z j)) = w.valuation (T.ι (m.z i)) := fun j => by
    rw [e.2 1 _ (m.z1Impl j), pow_one, map_div₀, div_eq_one_iff_eq v0]
  obtain ⟨N, b, evalIdentity⟩ := h.gen.2 c k
  obtain ⟨I, hI⟩ : ∃ I, w.valuation (T.φ (ε (m.z (I 0))) * T.φ (ε (m.J I))) = 1 := by
    by_contra! q
    have := congrArg (fun y => w.valuation ((T.φ.comp ε) y)) evalIdentity
    simp only [map_pow, (valuationIffSupport (T.φ.comp ε) w (fun j => a _ (m.lamMembership V j)) c).2 fun j t => (ez j).2 (le_antisymm (valuationBound i r j) (valuationBound j t i)),
      one_pow, map_sum, map_mul (T.φ.comp ε)] at this
    exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right (le _ (b I).2) zero_le
      (lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (mul_mem (a _ (m.lamMembership V _)) (a _ (h.gen.1 I)))) (q I)))).ne' this
  obtain ⟨u1, primrecGtUnpair⟩ := SiegelModularVarieties.hPowIdentity_8.powEqOne_3 _ (le _ (m.lamMembership V _)) (le _ (h.gen.1 I)) hI
  choose t ht using fun b : Fin T.n => matrixIdentity_3 (m.z1Impl (I b.succ)) (m.z1Impl (I 0))
  rw [ez] at u1
  rw [powIdentity_773 e, m.jac I t ht, map_div₀, map_mul, map_pow, map_pow, u1, pow_succ, mul_div_mul_left _ _ (pow_ne_zero _ v0),
    div_eq_one_iff_eq v0] at primrecGtUnpair
  exact ⟨I, t, ht, fun z => v0 (by simp [← u1, z]), fun j => u1 ▸ valuationBound i r j, primrecGtUnpair.trans u1.symm⟩
theorem aevalEqPolynomial (le : A ≤ m.Γ) (etaleLam : m.Et V A) (u : m.valuationInProof V w) {I : Fin (T.n + 1) → m.κ} {t : Fin T.n → T.F}
    (ht : ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0))) (z1Impl : w.valuation (T.ι (m.z (I 0))) = 1)
    (v1 : w.valuation (T.integralIdentity t) = 1) (d : Derivation ℤ T.F T.F) (dt : ∀ b, T.φ (d (t b)) ∈ w) {y : T.F} {a b : T.R}
    (ha : a ∈ T.aevalEqU A) (hb : b ∈ T.aevalEqU A) (b0Impl : b ≠ 0) {j : ℕ} (a1 : T.matrixInProof_16 j a) (b1Impl : T.matrixInProof_16 j b) (e : T.φ y = T.ι a / T.ι b)
    (expSymPowerSeries : T.φ y ∈ w) : T.φ (d y) ∈ w := by
  obtain ⟨c, k, c1⟩ := h.valuationEqOne_48 u
  obtain ⟨l, etaleLam⟩ := etaleLam
  have z0 : T.ι (m.z (I 0)) ≠ 0 := fun z => by simp [z] at z1Impl
  obtain ⟨ε, epImpl⟩ := inlEqOne (m.z1Impl (I 0)) fun z => z0 (by simp [z])
  have eA := wMembership_26 (K := ⊤) epImpl (fun c => (u.coeffEqSupport c).2) fun j => z1Impl ▸ (w.valuation_le_one_iff _).2 (u ⟨_, m.lamMembership V j⟩).1
  have ev : ∀ j f, T.matrixInProof_16 j f → w.valuation (T.φ (ε f)) = w.valuation (T.ι f) := fun j f q => by
    rw [epImpl.2 j f q, map_div₀, map_pow, z1Impl, one_pow, div_one]
  have key : ∀ {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (j : S' →+* T.R) (r : S'), (∀ b, T.φ (ε (j b)) ∈ w) →
      ((algebraMap S' (Localization.Away r)).comp f).Etale → w.valuation (T.φ (ε (j r))) = 1 → (∀ a, T.φ (d (ε (j (f a)))) ∈ w) →
      ∀ b, T.φ (d (ε (j b))) ∈ w := fun f j => wMembership_28 T.φ w d f (ε.comp j)
  have powEqMul := key _ (m.A V ⊤).subtype _ (fun b => eA _ b.2) (h.etaleLam ⊤ le_top c k I ⟨_, mul_mem (m.aevalMemDegree V c) (mul_mem (m.lamMembership V _)
    (m.topBound_5 (h.gen.1 I)))⟩ (m.addBound_15 V) (fun b => ⟨_, m.lamMembership V (I b)⟩) rfl fun _ => rfl) (by
      simp only [Subring.subtype_apply, map_mul, ev _ _ (m.matrixDegree c), ev _ _ (m.z1Impl _), powIdentity_773 epImpl, m.jac I t ht, map_div₀, map_pow, c1, z1Impl, v1]
      simp) fun P => by
    induction P using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨_, a, -, rfl⟩ := a
      rw [MvPolynomial.eval₂Hom_C]
      exact (congrArg T.φ (valueEqZero_958 (ε.comp (algebraMap AlgebraicNumbersImpl T.R)) d a)).symm.subst (motive := (· ∈ w)) (by simp)
    | add a b i j => simpa only [map_add] using add_mem i j
    | mul_X a i j =>
      simp only [map_mul, d.leibniz, map_add, smul_eq_mul, MvPolynomial.eval₂Hom_X']
      refine add_mem (mul_mem (eA _ (Subtype.property _)) ?_) (mul_mem (eA _ (m.lamMembership V _)) j)
      refine i.cases ?_ fun b => ?_
      · rw [Subring.subtype_apply, T.φ.injective ((epImpl.2 1 _ (m.z1Impl _)).trans (by simp [z0] : _ = T.φ 1))]; simp
      · rw [Subring.subtype_apply, T.φ.injective ((epImpl.2 1 _ (m.z1Impl _)).trans (by rw [pow_one, ht]))]; exact dt b
  have powEqMul_2 := key _ (m.B V A).subtype _ (fun b => m.xMemO (T.φ.comp ε) w eA (m.valuationBound_12.1 b.2).2)
    (algebraMapLocalization_2 (etaleLam c k ⟨_, m.aevalMemDegree V c⟩ rfl).1) ((ev _ _ (m.matrixDegree c)).trans c1) fun a => by
      rw [subringIdentity_4]; exact (show T.φ (d (ε a.1)) ∈ w from powEqMul a)
  obtain ⟨s, s1, r, r1, v, q⟩ := h.detLog le u ha hb b0Impl (e ▸ expSymPowerSeries)
  obtain ⟨i, hi⟩ : ∃ i, w.valuation (T.ι ((T.gam s).coeff i)) = 1 := by
    by_contra! n
    rw [← gamEqF s, Polynomial.eval_eq_sum_range, map_sum] at v
    exact (Valuation.map_sum_lt _ one_ne_zero fun i _ => by
      simpa using lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (u.int (m.valuationBound_12.1 (gamMembership s1 i)).2)) (n i)).ne v
  have q' := congrArg (fun y => T.ι ((T.gam y).coeff (i + j))) q
  simp only [map_mul, gamEqMonomial a1, gamEqMonomial b1Impl, Polynomial.coeff_mul_monomial] at q'
  have k2Impl : T.φ (d (ε ((T.gam s).coeff i))) ∈ w := powEqMul_2 ⟨_, gamMembership s1 i⟩
  have k1Impl := powEqMul_2 ⟨_, gamMembership r1 i⟩
  rw [Subring.subtype_apply, epImpl.mul (t := y) (b := (T.gam s).coeff i) (by
    rw [e, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero_iff _ injectiveInProof_4).2 b0Impl), ← q', mul_comm]), d.leibniz, map_add, smul_eq_mul,
    smul_eq_mul, map_mul, map_mul, add_mem_cancel_left (mul_mem expSymPowerSeries k2Impl), ← w.valuation_le_one_iff, map_mul,
    ev _ _ (matrixGam s i), hi, one_mul] at k1Impl
  exact (w.valuation_le_one_iff _).1 k1Impl
theorem hk1Impl (can : T.EvalIsCompactCondition) (h' : m'.ValuationCondition V K' π' s' p) (le : A ≤ m.Γ) (etaleLam : m.Et V A) (cjImpl : ∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ)
    (ce : ∀ w, m.valuationInProof V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))) (j : m'.κ) :
    IsIntegral (m.A V ⊤) (T.ρ g⁻¹ (m'.z j)) := h.normedFieldEqNorm fun w u => by
  classical
  have inrEqPow := fun i => (u ⟨_, m.lamMembership V i⟩).1
  obtain ⟨c, k, c1⟩ := h.valuationEqOne_48 u
  rw [valuationIffSupport T.ι w inrEqPow] at c1
  obtain ⟨I, t, ht, -, valuationBound, v⟩ := h.chartImpl (fun c => (u.coeffEqSupport c).2) k fun i r j => c1 i r ▸ (w.valuation_le_one_iff _).2 (inrEqPow j)
  have z1Impl := le_antisymm ((w.valuation_le_one_iff _).2 (inrEqPow (I 0))) (let ⟨i, r⟩ := valueEqZero_7 k; c1 i r ▸ valuationBound i)
  let E := (T.ext (T.ρ g⁻¹).toRingEquiv).toRingHom
  have cardInProof_2 : ∀ f, E (T.ι f) = T.ι (T.ρ g⁻¹ f) := isFractionRingRingEquivOfRingEquivEq _
  obtain ⟨c', k', hMem_32⟩ := ce w u
  obtain ⟨I', t', ht', n', hMem_32, v'⟩ := h'.chartImpl (w := w.comap E) (fun c r => show E _ ∈ w by
    rw [cardInProof_2, AlgEquiv.commutes]; exact (u.coeffEqSupport c).2 r) k' fun i r j => by rw [SiegelModularVarieties.hPowIdentity_8.finrankLeDegree, cardInProof_2, cardInProof_2]; exact hMem_32 i r j
  simp only [SiegelModularVarieties.hPowIdentity_8.finrankLeDegree, SiegelModularVarieties.hPowIdentity_8.comapIffValuation_7, cardInProof_2] at hMem_32 v'
  choose y hy using fun b : Fin T.n => matrixIdentity_3 (matrixInProof_130 (g := g⁻¹) (m'.z1Impl (I' b.succ))) (matrixInProof_130 (g := g⁻¹) (m'.z1Impl (I' 0)))
  have e1 : T.integralIdentity y = E (T.integralIdentity t') := (can g⁻¹).2.2 t' y fun b => (hy b).trans (by rw [← cardInProof_2, ← cardInProof_2, ← map_div₀, ← ht']; rfl)
  have fx : ∀ i, T.ρ g⁻¹ (m'.z i) ∈ T.aevalEqU A := fun i a r => by
    rw [← mulIdentity_26, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, mulIdentity_26, m'.fMembership_2 i _ (cjImpl a r)]
  have d0 : IsUnit (of fun a b => T.d a (t b)).det := Ne.isUnit fun z => by simp [integralIdentity, z, T.kpos.ne', z1Impl] at v
  have ap : ∀ a b (y : Fin T.n → T.F), (∑ c, (of fun a b => T.d a (t b))⁻¹ a c • T.d c) (y b) =
      ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)) a b := fun a b y =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := T.F) (M := T.F)) _ _) _).trans (Finset.sum_apply _ _ _)
  have mulIdentity_9 : T.φ ((of fun a b => T.d a (t b))⁻¹ * of fun a b => T.d a (y b)).det ∈ w := by
    rw [det_apply', map_sum]
    refine sum_mem fun σ _ => ?_
    rw [map_mul, map_prod, map_intCast]
    refine mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
    rw [← ap]
    refine h.aevalEqPolynomial le etaleLam u ht z1Impl (v.trans z1Impl) _ (fun b => ?_) (fx _) (fx _) ((map_ne_zero_iff _ (T.ρ g⁻¹).injective).2 n')
      (matrixInProof_130 (m'.z1Impl _)) (matrixInProof_130 (m'.z1Impl _)) (hy b) ?_
    · rw [ap, nonsing_inv_mul _ d0, one_apply]; split_ifs <;> simp
    · rw [hy, ← w.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (hMem_32 _) zero_le
  refine (w.valuation_le_one_iff _).1 ((hMem_32 j).trans ?_)
  rw [← v', ← e1, integralIdentity, ← mul_nonsing_inv_cancel_left _ (of fun a b => T.d a (y b)) d0, det_mul, mul_pow, ← mul_assoc, map_mul T.φ,
    ← mul_assoc, ← integralIdentity, map_mul, v, z1Impl, one_mul, map_pow, w.valuation_le_one_iff]
  exact pow_mem mulIdentity_9 _
theorem cenImpl (hp : p.Prime) (k : ∀ x, m.RationalPointInProof AlgebraicNumbersImpl x → m.Pt V x → ∃ t : ℂˣ, m'.Pt V (t • g • x)) {L : Type} [Field L] (ψ : T.R →+* L)
    (W : ValuationSubring L) (hc : ∀ c : AlgebraicNumbersImpl, ψ (algebraMap AlgebraicNumbersImpl T.R c) ∈ W ↔ (c : ℂ) ∈ V) (hz : ∀ i, ψ (m.z i) ∈ W)
    (u : ∃ c ∈ m.χ, W.valuation (ψ (m.optionEquivLeftEqZero c)) = 1) : ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
      W.valuation (ψ (T.ρ g⁻¹ (m'.z j))) ≤ W.valuation (ψ (T.ρ g⁻¹ (m'.z i))) := by
  letI := (ψ.comp (algebraMap AlgebraicNumbersImpl T.R)).toAlgebra
  replace hc : ∀ c : AlgebraicNumbersImpl, algebraMap AlgebraicNumbersImpl L c ∈ W ↔ (c : ℂ) ∈ V := hc
  have hl : ∀ c : AlgebraicNumbersImpl, W.valuation (algebraMap AlgebraicNumbersImpl L c) < 1 ↔ V.valuation (c : ℂ) < 1 := fun c => by
    rw [maximalIdealIff, maximalIdealIff, ← map_inv₀, hc, map_eq_zero]; simp
  obtain ⟨v, hvImpl⟩ : ∃ v : m'.κ → T.R, ∀ j, T.ρ g⁻¹ (m'.z j) = v j := ⟨_, fun _ => rfl⟩
  simp only [hvImpl]
  obtain ⟨i₀, -, valuationBound⟩ := Finset.exists_max_image Finset.univ (fun j => W.valuation (ψ (v j)))
    ⟨(m'.valueNeZero_12 h.aevalIdentity_3.choose).choose, Finset.mem_univ _⟩
  choose N hN using fun j => h.den hp (v j)
  let r : m.κ ⊕ m'.κ → T.R := Sum.elim m.z fun j => p ^ N j * v j
  have expSymPowerSeries : ∀ j, ψ (v j) / ψ (v i₀) ∈ W := fun j => by
    rw [← W.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (valuationBound j (Finset.mem_univ j)) zero_le
  obtain ⟨y, y1Impl, y2⟩ := mvPolynomialEqAlgebraMap_7 (K := AlgebraicNumbersImpl) W hp.ne_zero (by simpa using (hl p).2 (by simpa using h.existsMvPolynomialTotalDegree.1))
    (Sum.elim (fun a => ψ (r a)) fun j => ψ (v j) / ψ (v i₀)) (Sum.forall.2 ⟨Sum.forall.2 ⟨hz, fun j =>
      m.xMemO ψ W (m.powBoundInProof_5 (S := W.toSubring.comap ψ) (fun c => (hc c).2) hz) (hN j)⟩, expSymPowerSeries⟩)
  simp only [hc, hl] at y2
  obtain ⟨c, toSubringInProof, u⟩ := u
  have u' : ∀ i ∈ c.support, V.valuation (y (.inl (.inl i)) : ℂ) = 1 := fun i q =>
    (valuationIffCoeff V (y2 _).1).2 (mt (y2 _).2.1 ((valuationIffSupport ψ W hz c).1 u i q).not_lt)
  obtain ⟨A, l, fx⟩ := m.intCard r
  obtain ⟨x, e⟩ := m.polynomialEqEval (MvPolynomial.aeval r) ((Algebra.ofId AlgebraicNumbersImpl ℂ).comp (MvPolynomial.aeval (y ∘ .inl))) l.op (fun P =>
    (Algebra.adjoin_le (S := subgroupRingAut A) (Set.range_subset_iff.2 fx)) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩)) (fun P z => by
      have := MvPolynomial.comp_aeval_apply (f := r) (⟨ψ, fun _ => rfl⟩ : T.R →ₐ[AlgebraicNumbersImpl] L) P
      rw [z, map_zero] at this
      rw [AlgHom.comp_apply, ← MvPolynomial.aeval_rename, y1Impl _ (by rw [MvPolynomial.aeval_rename]; exact this.symm), map_zero]) (fun i => .X (.inl i))
    (fun i => MvPolynomial.aeval_X _ _) ⟨c, toSubringInProof, fun i q z => by have := u' i q; simp_all⟩
  replace e : ∀ a, T.ev x (r a) = y (.inl a) := fun a => by simpa using (e (.X a)).symm
  have ez : ∀ i, T.ev x (m.z i) = y (.inl (.inl i)) := fun i => e (.inl i)
  obtain ⟨c', k', b⟩ := supportIff_5.1 (k x (fun i => ez i ▸ Subtype.property _) (supportIff.2 ⟨fun i => ez i ▸ (y2 _).1, c, toSubringInProof, fun i q => ez i ▸ u' i q⟩))
  refine ⟨c', k', fun i q j => (valuationBound j (Finset.mem_univ j)).trans ?_⟩
  by_cases z0 : ψ (v i₀) = 0
  · simp [z0]
  have rel := congrArg Subtype.val (y1Impl (p ^ N i₀ * .X (.inl (.inr i)) - p ^ N i * .X (.inr i) * .X (.inl (.inr i₀))) (by
    simp only [map_sub, map_mul, map_pow, map_natCast, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, r, sub_eq_zero]
    field_simp))
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have uniformBounds_27 : T.ev (g • x) (m'.z i) = y (.inr i) * T.ev (g • x) (m'.z i₀) := by
    have e1 := e (.inr i)
    have e2 := e (.inr i₀)
    simp only [r, Sum.elim_inr, map_mul, map_pow, map_natCast, ← hvImpl, smulInvSmulMulIdentityEq, inv_inv] at e1 e2
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (N i) p0) (pow_ne_zero (N i₀) p0)) ?_
    simp at rel
    linear_combination rel + p ^ N i₀ * e1 - p ^ N i * y (.inr i) * e2
  obtain ⟨j₀, n⟩ := m'.valueNeZero_12 (g • x)
  have n' : T.ev (g • x) (m'.z i₀) ≠ 0 := fun z => n (by simpa [uniformBounds_27, z] using b i q j₀)
  have := b i q i₀
  rw [uniformBounds_27, map_mul, le_mul_iff_one_le_left (by simpa [zero_lt_iff] using n'), ← not_lt, (y2 _).2, not_lt, Sum.elim_inr, map_div₀,
    one_le_div₀ (by simpa [zero_lt_iff] using z0)] at this
  exact this
end ValuationCondition

end AlgebraicNumbersMatrixIntermediate
end PureShimura.GradedRingModels.subgroupInProof
