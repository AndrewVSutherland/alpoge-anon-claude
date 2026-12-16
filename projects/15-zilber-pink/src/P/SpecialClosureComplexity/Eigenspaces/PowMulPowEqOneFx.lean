import P.SpecialClosureComplexity.Eigenspaces.ArithmeticAction

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations.A
open Matrix Filter Topology IsUltrametricDist PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module
open NormedSpace (exp)
open E (canonicalHeights_3 subfieldInProof_2 subringInProof_13)
open SpecialClosureComplexity (adjoinFiniteDimensional PrimeValuationPrimesCondition)
open E.ContinuousOnPiNormIntLeOneTheory (mvPolynomialIdentity_8 zeroLeOnePadic submoduleInProof_31)
open SubgroupZModCondition (isAlgebraicIff)
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice n}

theorem sumLeCard_18 (mk : lieInProof n) {Q : FlipCondition n ℤ} (hQ : (adjoinEqA ℝ Q).PosDef) {s s' : FlipCondition n ℚ_[l]} (i : s' * s = 1)
    (q : sᵀ * adjoinEqA ℚ_[l] Q * s = adjoinEqA ℚ_[l] Q) {ι : Type} [Finite ι] (F : ∀ (R : Type) [CommRing R], FlipCondition n R → FlipCondition n R → ι → R)
    (f1 : ∀ (R : Type) [CommRing R] (S : Subring R) e e', subalgebraInProof S e → subalgebraInProof S e' → ∀ p, F R e e' p ∈ S)
    (f2 : ∀ (R R' : Type) [CommRing R] [CommRing R'] (f : R →+* R') e e' p, f (F R e e' p) = F R' (f.mapMatrix e) (f.mapMatrix e') p)
    (f3Impl : ∀ (k : ℕ) u u', F ℚ_[l] (s ^ k * u) (u' * s' ^ k) = F ℚ_[l] u u') {ε : ℝ} (h : 0 < ε) :
    ∃ (e e' g g' : FlipCondition n ℚ) (k j : ℕ), 0 < j ∧ e * e' = 1 ∧ g * g' = 1 ∧ subalgebraInProof (subringInProof_37 l) (g * e') ∧ subalgebraInProof (subringInProof_37 l) (e * g') ∧
      F ℚ e e' = F ℚ g g' ∧ ‖s' ^ (k + j) * idealEqFinrank ℚ_[l] (g * e') * s ^ k - 1‖ < ε := by
  obtain ⟨C, H⟩ := polynomialIdentity (l := l) mk hQ
  have ikImpl : ∀ k : ℕ, s' ^ k * s ^ k = 1 := fun k => pow_mul_pow_eq_one k i
  choose e e' G b using fun k : ℕ => H _ _ (ikImpl k) (inv_pow' q k)
  obtain ⟨X, -, φ, finsuppAntidiagIffDegree, tt⟩ := (isCompact_closedBall (0 : FlipCondition n ℚ_[l]) 1).tendsto_subseq
    (x := fun k : ℕ => s' ^ k * idealEqFinrank ℚ_[l] (e k)) fun k => mem_closedBall_zero_iff.2 (G k).b
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 tt.cauchySeq ε h
  choose B hB using f1 _ BsImpl (of fun i j k => e k i j) (of fun i j k => e' k i j)
    (fun i j => ⟨C, fun k => (b k i j).1⟩) fun i j => ⟨C, fun k => (b k i j).2⟩
  have mem : ∀ k p, F ℚ (e k) (e' k) p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉ := fun k p => by
    obtain ⟨z, hz⟩ := xEqZ (f1 _ _ _ _ (G k).s (G k).s' p) (by
      have m := f1 _ _ _ _ (normIffSubalgebra.1 (G k).b) (normIffSubalgebra.1 (G k).b') p
      rw [← f3Impl k, ← mul_assoc, mul_assoc _ (s ^ k), mul_eq_one_comm.1 (ikImpl k), one_mul, mul_one, ← f2] at m
      exact m)
    have v := hB p k
    rw [show F (ℕ → ℚ) (of fun i j k => e k i j) (of fun i j k => e' k i j) p k = F ℚ (e k) (e' k) p from
      f2 _ _ (Pi.evalRingHom (fun _ : ℕ => ℚ) k) _ _ p, hz, Rat.cast_intCast] at v
    refine ⟨z, abs_le.1 ?_, hz.symm⟩
    exact_mod_cast v.trans (Int.le_ceil _)
  obtain ⟨x, y, lt, eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => F ℚ (e (φ (N + k))) (e' (φ (N + k))))
    (t := {f | ∀ p, f p ∈ (Int.cast : ℤ → ℚ) '' Set.Icc (-⌈B p⌉) ⌈B p⌉}) (fun k => mem _)
    (Set.Finite.pi' fun p => (Set.finite_Icc _ _).image _)
  have d := hN (N + y) le_self_add (N + x) le_self_add
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (finsuppAntidiagIffDegree (Nat.add_lt_add_left lt N))
  simp only [Function.comp, dist_eq_norm] at d
  generalize φ (N + x) = k at hj eq d
  generalize φ (N + y) = k' at hj eq d
  refine ⟨e k, e' k, e k', e' k', k, j + 1, j.succ_pos, (G k).inv, (G k').inv, (G k').s.mul (G k).s', (G k).s.mul (G k').s', eq,
    lt_of_eq_of_lt ?_ ((finrankEqProd (G k).b' _).trans_lt d)⟩
  rw [sub_mul, mul_assoc (s' ^ k), ← mul_assoc (idealEqFinrank _ (e k)), ← map_mul, (G k).inv, map_one, one_mul, ikImpl, ← add_assoc, ← hj, map_mul]
  simp only [mul_assoc]

theorem yIdentity_25 (𝒩 : Submodule ℚ_[l] (FlipCondition n ℚ_[l])) {t : ℕ → ℚ_[l]} {a : ℕ → FlipCondition n ℚ_[l]} {X} (h : ∀ i, t i ≠ 0 ∧ 1 + t i • a i - 1 ∈ 𝒩)
    (ha : Tendsto a atTop (𝓝 X)) : X ∈ 𝒩 := 𝒩.closed_of_finiteDimensional.mem_of_tendsto ha (.of_forall fun i =>
  (𝒩.smul_mem_iff (h i).1).1 (add_sub_cancel_left 1 (t i • a i) ▸ (h i).2))

theorem zEqZero_8 {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) {w : FlipCondition n ℚ_[l]} (a : MvPolynomialIsHomogeneousCondition L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) :
    ∃ y, (∀ 𝒩 : Submodule ℚ_[l] (FlipCondition n ℚ_[l]), (∀ m : ℕ, w ^ m - 1 ∈ 𝒩) → ad L ℚ_[l] y ∈ 𝒩) ∧
      (∀ G : Submonoid (FlipCondition n ℚ_[l]), w ∈ G → Tn l G (ad L ℚ_[l] y)) ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, MvPolynomialIsHomogeneousCondition L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := logLeNatAbs (l := l) d
  obtain ⟨y, rfl⟩ := E.ContinuousOnPiNormIntLeOneTheory.aevalEqPolynomial hJImpl X _ b (fun k => ⟨pow_ne_zero k analyticAtInProof, by rw [a1]; exact succPowSucc a _⟩) tendstoGtAtTop_10 a2
  refine ⟨y, fun 𝒩 h => yIdentity_25 𝒩 (fun k => ⟨pow_ne_zero k analyticAtInProof, by rw [a1]; exact h _⟩) a2,
    fun G m => Tn.filterUpwardsMetric (fun k => by rw [a1]; exact pow_mem m _) a2, fun z hz => ?_, fun s hs e => logLePow_5 d a1 a2 (by rw [hs y, e])⟩
  have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
  have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
  rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem computablePredGtPrime_3 {V : adjoinFiniteDimensional n ℚ_[l]} {A : FlipCondition n ℚ_[l]} (s : ∀ x ∈ V, A *ᵥ x ∈ V) (h : ∀ x ∈ V, A *ᵥ A *ᵥ x = 0 → A *ᵥ x = 0) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ x ∈ V, ∃ z ∈ V, ‖z‖ ≤ b * ‖x‖ ∧ A *ᵥ (x - A *ᵥ z) = 0 := by
  have le : V.map A.mulVecLin ≤ V := by rintro _ ⟨x, m, rfl⟩; exact s x m
  have inj : ∀ x ∈ V.map A.mulVecLin, A *ᵥ x = 0 → x = 0 := by rintro _ ⟨x, m, rfl⟩; exact h x m
  have e := Submodule.eq_of_le_of_finrank_eq (Submodule.map_mono (f := A.mulVecLin) le) (finrankIdentity_12 inj)
  obtain ⟨C, -, hC⟩ := ((A * A).mulVecLin.domRestrict (V.map A.mulVecLin)).exists_antilipschitzWith
    (eq_bot_iff.2 fun x m => Subtype.ext (inj _ x.2 (h _ (le x.2) ((mulVec_mulVec _ _ _).trans m))))
  refine ⟨max 1 (C * ‖A‖), le_max_left _ _, fun x m => ?_⟩
  obtain ⟨y, my, eyImpl⟩ := e.ge ⟨x, m, rfl⟩
  obtain ⟨z, idealMvPolynomial, rfl⟩ := e.ge my
  replace eyImpl : A *ᵥ A *ᵥ z = A *ᵥ x := eyImpl
  have d : dist z 0 ≤ C * dist ((A * A) *ᵥ z) ((A * A) *ᵥ 0) := hC.le_mul_dist ⟨z, idealMvPolynomial⟩ 0
  rw [mulVec_zero, dist_zero_right, dist_zero_right, ← mulVec_mulVec, eyImpl] at d
  exact ⟨z, le idealMvPolynomial, d.trans ((mul_le_mul_of_nonneg_left (normBoundInProof_12 A x) C.2).trans ((mul_assoc _ _ _).symm.trans_le
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))), by rw [mulVec_sub, eyImpl, sub_self]⟩

section
variable {π π' : FlipCondition n ℚ_[l]}
theorem subIffNonUnitalAlgebra {W : adjoinFiniteDimensional n ℚ_[l]} {v : FlipCondition n ℚ_[l]} (h : ValuationSubringRelativeInequality L W v) (k : ∀ x ∈ W, ad L ℚ_[l] x ∈ nonUnitalSubalgebra π π') : CharZeroDetCondition L π π' v :=
  subIff_53.2 ⟨h.1, NonUnitalAlgebra.adjoin_le (S := nonUnitalSubalgebra π π') (by rintro _ ⟨x, m, rfl⟩; exact k x m) h.2.2⟩
variable (L π π') in
def ZcImpl (ζ : FlipCondition n ℚ_[l]) : Prop := CharZeroDetCondition L π π' ζ ∧ ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 ∧ ∀ g, CharZeroDetCondition L π π' g → g * ζ = ζ * g
theorem ZcImpl.fderivIdentity {ζ : FlipCondition n ℚ_[l]} (h : ZcImpl L π π' ζ) : ‖ζ‖ ≤ 1 ∧ ∃ ζ', ZcImpl L π π' ζ' ∧ ζ * ζ' = 1 := by
  obtain ⟨ζ', i, b, b'⟩ := unfoldInl (h.2.1.trans_lt (pow_lt_one₀ tendstoGtAtTop.le residueIffSub two_ne_zero))
  refine ⟨b, ζ', ⟨h.1.fderivIdentity i, ?_, fun g a => ?_⟩, i⟩
  · rw [norm_sub_rev, show 1 - ζ' = (ζ - 1) * ζ' by rw [sub_mul, i, one_mul]]
    exact (finrankEqProd b' _).trans h.2.1
  · rw [← mul_one (ζ' * g), ← i, ← mul_assoc, mul_assoc ζ', h.2.2 g a, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
theorem ZcImpl.ackMembership : ZcImpl L π π' 1 := ⟨CharZeroDetCondition.ackMembership, by simp, by simp⟩
variable (L π π') in
def idealMvPolynomial (H : Submonoid (FlipCondition n ℚ_[l])) : Submonoid (FlipCondition n ℚ_[l]) where
  carrier := {g | ∃ α ∈ H, CharZeroDetCondition L π π' α ∧ ∃ ζ, ZcImpl L π π' ζ ∧ g = α * ζ}
  one_mem' := ⟨1, one_mem _, CharZeroDetCondition.ackMembership, 1, ZcImpl.ackMembership, (one_mul 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, a, ζ, z, rfl⟩ ⟨β, m', a', ξ, z', rfl⟩
    refine ⟨_, mul_mem m m', a.mul a', ζ * ξ, ⟨z.1.mul z'.1, ?_, fun g b => by
      rw [← mul_assoc, z.2.2 g b, mul_assoc, z'.2.2 g b, mul_assoc]⟩, by
      rw [mul_assoc, ← mul_assoc ζ, ← z.2.2 β a', mul_assoc, mul_assoc]⟩
    rw [show ζ * ξ - 1 = ζ * (ξ - 1) + (ζ - 1) by noncomm_ring]
    exact addLeMax_4 ((nlImpl z.fderivIdentity.1 _).trans z'.2.1) z.2.1
theorem powPosFilterUpwards (H : Submonoid (FlipCondition n ℚ_[l])) {c : MatrixMvPolynomialCondition n ℚ_[l]} (li : ad L ℚ_[l] c ∈ nonUnitalSubalgebra π π') (f : π' *ᵥ c = c) :
    Tn l (idealMvPolynomial L π π' H) (ad L ℚ_[l] c) := fun ε e => by
  have p2 := pow_pos (tendstoGtAtTop (l := l)) 2
  filter_upwards [evalEqZero_8 (l := l) ‖c‖ p2, evalEqZero_8 (l := l) (‖c‖ ^ 2) (mul_pos e p2)] with k k1Impl k2Impl
  have t0 : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero k analyticAtInProof
  obtain ⟨h, -, r, erImpl, b⟩ := expEqNorm (L := L) (Submodule.smul_mem _ ((l : ℚ_[l]) ^ k) (Submodule.mem_span_singleton_self c))
    (by rw [norm_smul, norm_pow]; exact k1Impl.le)
  have kkImpl : ∀ {p p' : FlipCondition n ℚ_[l]}, ad L ℚ_[l] c ∈ nonUnitalSubalgebra p p' → CharZeroDetCondition L p p' _ := fun m => subIffNonUnitalAlgebra h fun x a => by
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [matrixMapSmulEq]; exact SMulMemClass.smul_mem d m
  refine ⟨ad L ℚ_[l] c + ((l : ℚ_[l]) ^ k)⁻¹ • r, ⟨1, one_mem _, CharZeroDetCondition.ackMembership, _, ⟨kkImpl li, normBoundInProof_23 h, fun g a =>
    (kkImpl (p := g) (p' := 0) ⟨by rw [a.1 c, a.aevalEqU f], mul_zero _⟩).2.1.symm⟩, ?_⟩, ?_⟩
  · rw [one_mul, erImpl, smul_add, smul_inv_smul₀ t0, matrixMapSmulEq, add_assoc]
  · rw [add_sub_cancel_left, norm_smul, norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 t0)]
    rw [norm_smul, mul_pow, pow_two ‖(l : ℚ_[l]) ^ k‖, mul_assoc] at b
    rw [← norm_pow] at k2Impl
    exact lt_of_mul_lt_mul_right (b.trans_lt ((mul_lt_mul_of_pos_left k2Impl (norm_pos_iff.2 t0)).trans_eq (mul_assoc _ _ _).symm)) p2.le
end

theorem normBoundInProof_77 {ζ : FlipCondition n ℚ_[l]} (h : ‖ζ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) (N : ℕ) : ‖ζ ^ l ^ N - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ (N + 1) := by
  have p0 := tendstoGtAtTop (l := l)
  induction N with
  | zero => simpa using h.trans (pow_le_of_le_one p0.le residueIffSub.le two_ne_zero)
  | succ N ih =>
    obtain ⟨c, d, e⟩ := powLeExp_5 (ih.trans (pow_le_one₀ p0.le residueIffSub.le)) l
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at e
    rw [e, add_assoc, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℚ_[l], pow_succ' _ (N + 1)]
    exact addLeMax_4 ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ih p0.le)) ((norm_mul_le _ _).trans (mul_le_mul
      (d.trans (ih.trans (pow_le_of_le_one p0.le residueIffSub.le N.succ_ne_zero))) ih (norm_nonneg _) p0.le))

omit [Fact l.Prime] in
theorem subMembershipIff {D : Dt} {M : ℕ} {γ : memPts D.n} : γ ∈ D.subMembership M ↔ γ ∈ D.subMembership 1 ∧ adjoinEqA (ZMod M) γ.1 = 1 := by
  rw [(canonicalHeights D M).1, (canonicalHeights D 1).1, ← sub_eq_zero, ← map_one (adjoinEqA (ZMod M)), ← map_sub, ← Matrix.ext_iff]
  exact ⟨fun h => ⟨⟨h.1, fun _ _ => one_dvd _⟩, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 (h.2 i j)⟩,
    fun h => ⟨h.1.1, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (h.2 i j)⟩⟩

variable {D : Dt} {π π' : FlipCondition D.n ℚ} (r : ValuationSubmonoidCondition D.L π π')
include r
theorem subMembershipStrictBound {M : ℕ} (M0 : 0 < M) (sp : ∀ x, π *ᵥ x = x → ad D.L ℚ x ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.subMembership 3, CharZeroDetCondition D.L π π' (idealIdentity ℚ γ) ∧ A = idealIdentity ℚ γ - 1}) :
    ∃ ε > 0, ∀ g, CharZeroDetCondition D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') g → ‖g - 1‖ ≤ ε → ∀ ε' > 0,
      ∃ g' ∈ idealMvPolynomial D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') (mvPolynomialIdentity_8 l (D.subMembership M)), ‖g' - g‖ < ε' := by
  have hEqInProof_40 : ∀ S : Submodule ℚ_[l] (FlipCondition D.n ℚ_[l]), (∀ γ ∈ D.subMembership 3, CharZeroDetCondition D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') (idealIdentity ℚ_[l] γ) → idealIdentity ℚ_[l] γ - 1 ∈ S) →
      ∀ x, ad D.L ℚ_[l] (idealEqFinrank ℚ_[l] π *ᵥ x) ∈ S := fun S hS x =>
    (Submodule.span_le (p := S.comap (matrixInProof_14 D.L ℚ_[l] ∘ₗ (idealEqFinrank ℚ_[l] π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad D.L ℚ_[l] (idealEqFinrank ℚ_[l] π *ᵥ _) ∈ S
      rw [charZeroSubmoduleGt, ← charZeroGt]
      have m := sp _ (r.pp x)
      generalize ad D.L ℚ (π *ᵥ x) = A at m
      induction m using Submodule.span_induction with
      | mem A m =>
        obtain ⟨γ, m, a, rfl⟩ := m
        have e : idealEqFinrank ℚ_[l] (idealIdentity ℚ γ) = idealIdentity ℚ_[l] γ := flipConditionEq γ.1
        rw [map_sub, map_one, e]
        exact hS γ m (e ▸ a.map ℚ_[l])
      | zero => rw [map_zero]; exact S.zero_mem
      | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
      | smul c A _ a => rw [matrixSubIdentityEq]; exact S.smul_mem _ a) ((submoduleIff_3 (U := ⊤)).2 fun _ => trivial)
  replace r := r.map ℚ_[l]
  generalize idealEqFinrank ℚ_[l] π = P at r hEqInProof_40 ⊢
  generalize idealEqFinrank ℚ_[l] π' = P' at r hEqInProof_40 ⊢
  have u := detNeZero (R := ℚ_[l]) D.mem
  have b3Impl := zeroLeOnePadic (l := l) (D.subMembership 3)
  have auImpl : ∀ g ∈ idealMvPolynomial D.L P P' (mvPolynomialIdentity_8 l (D.subMembership M)), CharZeroDetCondition D.L P P' g := by rintro _ ⟨α, -, a, ζ, z, rfl⟩; exact a.mul z.1
  have valuationLePow : Bd (idealMvPolynomial D.L P P' (mvPolynomialIdentity_8 l (D.subMembership M))) := by
    rintro _ ⟨α, m, a, ζ, z, rfl⟩
    obtain ⟨b, α', m', i, -⟩ := zeroLeOnePadic _ α m
    obtain ⟨b', ζ', z', i'⟩ := z.fderivIdentity
    have e : α * ζ * (α' * ζ') = 1 := by rw [mul_assoc, z'.2.2 α' (a.fderivIdentity i), ← mul_assoc ζ, i', one_mul, i]
    exact ⟨(nlImpl b _).trans b', _, ⟨α', m', a.fderivIdentity i, ζ', z', rfl⟩, e, mul_eq_one_comm.1 e⟩
  obtain ⟨W, hW⟩ : ∃ W : adjoinFiniteDimensional D.n ℚ_[l], ∀ x, x ∈ W ↔ Tn l (idealMvPolynomial D.L P P' (mvPolynomialIdentity_8 l (D.subMembership M))) (ad D.L ℚ_[l] x) :=
    ⟨(aevalNeElim l _).comap (matrixInProof_14 D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ submoduleInProof_31 (W : Set (MatrixMvPolynomialCondition D.n ℚ_[l])) W := hEqInProof_40 _ fun γ m a x valuationBound => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 fun ε he => ?_) valuationBound
    rw [a.1.singleIdentity_3 (idealIdentityIdentity γ).1]
    filter_upwards [(hW x).1 valuationBound ε he] with k ⟨b, ⟨_, ⟨δ, m', rfl⟩, a', ζ, z, e⟩, d⟩
    have algebraicIndependentElim := a.fderivIdentity (idealIdentityIdentity γ).1
    have m1 := subMembershipLePow (one_dvd 3) m
    refine ⟨idealIdentity ℚ_[l] γ * b * idealIdentity ℚ_[l] γ⁻¹, ⟨_, ⟨γ * δ * γ⁻¹, subMembershipIff.2 ⟨mul_mem (mul_mem m1 (subMembershipIff.1 m').1) (inv_mem m1), by
      rw [Units.val_mul, Units.val_mul, map_mul, map_mul, (subMembershipIff.1 m').2, mul_one, ← map_mul, γ.mul_inv, map_one]⟩, by
      rw [idealIdentityIdentity_2, idealIdentityIdentity_2]⟩, (a.mul a').mul algebraicIndependentElim, ζ, z, ?_⟩, ?_⟩
    · rw [mul_assoc _ _ ζ, z.2.2 _ algebraicIndependentElim, ← mul_assoc, mul_assoc _ _ ζ, ← e, mul_add, add_mul, mul_one, (idealIdentityIdentity γ).1, mul_smul_comm,
        smul_mul_assoc]
    · rw [← sub_mul, ← mul_sub]
      exact ((finrankEqProd (b3Impl _ ⟨_, inv_mem m, rfl⟩).1 _).trans (nlImpl (b3Impl _ ⟨_, m, rfl⟩).1 _)).trans_lt d
  have padicIntDistinct : ∀ y, ad D.L ℚ_[l] y ∈ nonUnitalSubalgebra P P' → y - P *ᵥ y ∈ W := fun y li => (hW _).2 (powPosFilterUpwards _ (by
    rw [subIdentity]; exact sub_mem li (r.linearIndependentAdjoin (r.pp y))) (r.hCIdentity_2 _ (r.arithmeticActionImpl li.1)))
  obtain ⟨o, oneMemPow, powBoundInProof⟩ := submoduleEqV (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o (W ⊓ LinearMap.range P.mulVecLin), P *ᵥ b = 0 := fun b submoduleInProof_8 => by
    have k2Impl : ∀ y, ad D.L ℚ_[l] (P *ᵥ y) ∈ submoduleInProof_31 {P *ᵥ b} ⊥ := hEqInProof_40 _ fun γ m a x valuationBound => by
      obtain rfl : x = P *ᵥ b := valuationBound
      haveI : NeZero M := ⟨M0.ne'⟩
      obtain ⟨i, i0, auxTerm⟩ : ∃ i, 0 < i ∧ idealIdentity ℚ_[l] γ ^ i ∈ mvPolynomialIdentity_8 l (D.subMembership M) := ⟨Nat.card (FlipCondition D.n (ZMod M))ˣ, Nat.card_pos, γ ^ _,
        subMembershipIff.2 ⟨pow_mem (subMembershipLePow (one_dvd 3) m) _, congrArg Units.val ((map_pow (Units.map (adjoinEqA (ZMod M)).toMonoidHom) γ _).trans
          pow_card_eq_one')⟩, (map_pow (adjoinEqA ℚ_[l]) γ.1 _).symm⟩
      obtain ⟨j, j0Impl, disjointCen⟩ := finrankEqSubmodule (zeroLeOnePadic _) auxTerm (pow_pos (tendstoGtAtTop (l := l)) 2)
      have evalFderiv := (a.pow i).pow j
      obtain ⟨w, w1Impl, w2Impl, submoduleExpSym, -⟩ := zEqZero_8 D.mem evalFderiv.1 disjointCen.le
      have li := w1Impl (nonUnitalSubalgebra P P').toSubmodule fun m => (subIff_53.1 (evalFderiv.pow m)).2
      have toSubmoduleInProof_3 : P *ᵥ w ∈ W := by
        simpa using sub_mem ((hW w).2 (w2Impl _ ⟨_, pow_mem auxTerm j, evalFderiv, 1, ZcImpl.ackMembership, (mul_one _).symm⟩)) (padicIntDistinct w li)
      have e2 := submoduleExpSym (P *ᵥ b) (by
        rw [← r.act' li.1 (r.pp b), mulVec_mulVec b, r.sub, ← mulVec_mulVec]
        exact yEqZero_7 u fun x => by
          rw [← r.lamNeZero_2, ← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, neg_dotProduct, (oneMemPow _ b).1 submoduleInProof_8 _ ⟨id x _ toSubmoduleInProof_3, r.lieSub _ ⟨_, rfl⟩ _ ⟨_, rfl⟩⟩,
            neg_zero])
      choose A hA using (((canonicalHeights D 3).1 γ).1 m).2
      have e3Impl : γ.1 - 1 = (3 : ℤ) • (of A : FlipCondition D.n ℤ) := Matrix.ext fun p q => hA p q
      have e4 := E.ContinuousOnPiNormIntLeOneTheory.castRingHomIdentity (P *ᵥ b) (i * j) (mul_pos i0 j0Impl).ne' (of A) (by
        rw [← e3Impl, add_sub_cancel, map_sub, map_pow, map_one, sub_mulVec, one_mulVec, pow_mul]; exact sub_eq_zero.2 e2)
      rw [← e3Impl, map_sub, map_one] at e4
      exact e4
    rw [← r.pp, ← r.hCIdentity_2 (P *ᵥ b) (ext_iff_mulVec.2 fun y => by
      rw [← mulVec_mulVec, mulVecDotProductEq, show _ *ᵥ P *ᵥ b = 0 from k2Impl y _ rfl, neg_zero, zero_mulVec]), mulVec_mulVec, r.o, zero_mulVec]
  refine E.IsRegularIsAdicCompleteCondition.idealMembership_2 (l := l) valuationLePow {g | CharZeroDetCondition D.L P P' g} (fun g m x valuationBound => (auImpl g m).mul valuationBound) fun X t a h1 h2 h3 => ?_
  obtain ⟨y, rfl⟩ := E.ContinuousOnPiNormIntLeOneTheory.aevalEqPolynomial D.mem X t a (fun i => ⟨(h1 i).1, (h1 i).2.1⟩) h2 h3
  have li := yIdentity_25 (nonUnitalSubalgebra P P').toSubmodule (fun i => ⟨(h1 i).1, (subIff_53.1 (h1 i).2).2⟩) h3
  rw [← hW, ← sub_add_cancel y (P *ᵥ y)]
  refine add_mem (padicIntDistinct y li) ((powBoundInProof (W ⊓ LinearMap.range P.mulVecLin)).le ((oneMemPow _ _).2 fun x valuationBound => ?_)).1
  rw [← r.lamNeZero_2, z x valuationBound, zero_dotProduct]

theorem normEqPow_6 (mk : lieInProof D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : MatrixMvPolynomialCondition D.n ℚ} {x : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X)
    (oneLtValuation : ad D.L ℚ t * π = π * ad D.L ℚ t) (casesZero : ad D.L ℝ x * idealEqFinrank ℝ π = idealEqFinrank ℝ π * ad D.L ℝ x)
    (matrixAddBoundGt : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(isKillingDistinct D.L ℝ * matrixInProof_21 D.L fun i => (t i : ℝ))).PosDef)
    {s s' : FlipCondition D.n ℚ_[l]} (i : s * s' = 1) (a : CharZeroDetCondition D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') s)
    (h : ∀ z, idealEqFinrank ℚ_[l] π *ᵥ z = z → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', idealEqFinrank ℚ_[l] π *ᵥ z' = z' → (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ subfieldInProof_2 D l M, ∃ (j : ℕ) (w : FlipCondition D.n ℚ_[l]), 0 < j ∧ CharZeroDetCondition D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') w ∧ ‖w - 1‖ < ε ∧
      idealEqFinrank ℚ_[l] τ = s ^ j * w := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  obtain ⟨c₁, P, c1, ePImpl⟩ := dDistinct π
  obtain ⟨c₂, P', c2, hElimIdentity_11⟩ := dDistinct π'
  have aevalIff_5 : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have hQBound_5 : ∀ (K : Type) [Field K] [CharZero K], adjoinEqA K (-(isKillingDistinct D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(isKillingDistinct D.L K * matrixInProof_21 D.L fun i => (t i : K)) := fun K _ _ => by
    have := algebraMapIdentity_2 (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, torsionPointsEq, torsionPointsEq, map_one, map_pow, mapMatrixIdentity_6, this, aevalIff_5, matrixMapSmulEq, matrixInProof_21, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have mvPolynomialIff : ∀ (K : Type) [Field K] [CharZero K] z, (ad D.L K fun i => (t i : K)) *ᵥ z = 0 →
      (ad D.L K fun i => (t i : K)) *ᵥ idealEqFinrank K π *ᵥ z = 0 := fun K _ _ z hz => by
    rw [mulVec_mulVec, ← charZeroGt, ← map_mul, oneLtValuation, map_mul, charZeroGt, ← mulVec_mulVec, hz, mulVec_zero]
  have fx : ∀ (K : Type) [Field K] [CharZero K] g z, CharZeroDetCondition D.L (idealEqFinrank K π) (idealEqFinrank K π') g → ad D.L K z * idealEqFinrank K π = idealEqFinrank K π * ad D.L K z →
      g *ᵥ idealEqFinrank K π *ᵥ z = idealEqFinrank K π *ᵥ z → g *ᵥ z = z := fun K _ _ g z a c f => by
    have := a.aevalEqU ((r.map K).hCIdentity_2 _ ((r.map K).arithmeticActionImpl c))
    rwa [mulVec_sub, f, sub_left_inj] at this
  have pderivGt := r.map ℚ_[l]
  have st := fx _ s (fun i => (t i : ℚ_[l])) a (by rw [← charZeroGt, ← map_mul, oneLtValuation, map_mul]) (h _ (pderivGt.pp _) (mvPolynomialIff _ _ (valueEqZero_5 _))).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos tendstoGtAtTop 2
  obtain ⟨E, E', G, G', k, j, j0Impl, hBoundedDegreeIdentity_2, hProdMemIdentity, z1Impl, z2Impl, iooCarrier, mulIdentity_9⟩ := sumLeCard_18 (l := l) mk
    (Q := -(isKillingDistinct D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [hQBound_5]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) i' (by
      have e1 := MvPolynomialIsHomogeneousCondition.matrixInProof_21 (y := fun i => (t i : ℚ_[l])) a.1 i
      rw [st] at e1
      rw [hQBound_5, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.1.isKillingDistinct i])
    (fun R _ e e' => Sum.elim (existsMvPolynomialIdeal D.L T e e') (Sum.elim (fun p : _ × _ => (e' * adjoinEqA R P * e) p.1 p.2)
      fun p : _ × _ => (e' * adjoinEqA R P') p.1 p.2))
    (by
      rintro R _ S e e' m m' (p | p | p)
      exacts [sMembership_19 m m' p, ((m'.mul (subalgebraInProof.int P)).mul m) _ _, (m'.mul (subalgebraInProof.int P')) _ _])
    (by
      rintro R R' _ _ f e e' (p | p | p)
      exacts [mapMatrixIdentity_19 f p, by simp [mul_apply], by simp [mul_apply]])
    (fun k u u' => by
      have ikImpl := pow_mul_pow_eq_one k i'
      have b := (a.fderivIdentity i).pow k
      have e1 : u' * s' ^ k * adjoinEqA ℚ_[l] P * (s ^ k * u) = u' * adjoinEqA ℚ_[l] P * u := by
        rw [← flipConditionEq, ePImpl, matrixSubIdentityEq, mul_assoc u' (s' ^ k), mul_smul_comm, b.2.1, ← smul_mul_assoc, ← mul_assoc u', mul_assoc _ (s' ^ k),
          ← mul_assoc (s' ^ k), ikImpl, one_mul]
      have e2 : u' * s' ^ k * adjoinEqA ℚ_[l] P' = u' * adjoinEqA ℚ_[l] P' := by
        rw [← flipConditionEq, hElimIdentity_11, matrixSubIdentityEq, mul_assoc u', mul_smul_comm, b.2.2]
      funext p
      rcases p with p | p | p
      exacts [congrFun (mulIdentity_435 (succPowSucc a.1 k) ikImpl (powIdentity_42 (by rw [aevalIff_5, mulVec_smul, st]) k)) p, congrFun (congrFun e1 p.1) p.2,
        congrFun (congrFun e2 p.1) p.2]) (lt_min e p2)
  obtain ⟨analyticAtInProof_75, hAddEqMulLeMulOfNonnegRight⟩ := mulIdentity_717 (L := D.L) (T := T) hBoundedDegreeIdentity_2 hProdMemIdentity (funext fun p => congrFun iooCarrier (.inl p))
  have e1 : E' * adjoinEqA ℚ P * E = G' * adjoinEqA ℚ P * G := Matrix.ext fun p q => congrFun iooCarrier (.inr (.inl (p, q)))
  have e2 : E' * adjoinEqA ℚ P' = G' * adjoinEqA ℚ P' := Matrix.ext fun p q => congrFun iooCarrier (.inr (.inr (p, q)))
  have lieLeNorm : G * E' * (E * G') = 1 := by rw [mul_assoc, ← mul_assoc E', mul_eq_one_comm.1 hBoundedDegreeIdentity_2, one_mul, hProdMemIdentity]
  have powIdentity_61 : CharZeroDetCondition D.L π π' (G * E') := by
    refine ⟨analyticAtInProof_75, smul_right_injective _ (Int.cast_ne_zero.2 c1 : (c₁ : ℚ) ≠ 0) ?_, smul_right_injective _ (Int.cast_ne_zero.2 c2 : (c₂ : ℚ) ≠ 0) ?_⟩
    · have := congrArg (fun X => G * (X * E')) e1
      simp only [mul_assoc, hBoundedDegreeIdentity_2, mul_one] at this
      simp only [← mul_smul_comm _ (G * E'), ← smul_mul_assoc _ π, ← ePImpl]
      rw [mul_assoc, this, ← mul_assoc, hProdMemIdentity, one_mul]
    · simp only [← mul_smul_comm, ← hElimIdentity_11]
      rw [mul_assoc, e2, ← mul_assoc, hProdMemIdentity, one_mul]
  generalize G * E' = τ at *
  generalize E * G' = τ' at *
  obtain ⟨w, vAddRingChar⟩ : ∃ w, w = s' ^ (k + j) * idealEqFinrank ℚ_[l] τ * s ^ k := ⟨_, rfl⟩
  rw [← vAddRingChar] at mulIdentity_9
  have hPowMulPowEqOne : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have mvPowerSeries_51 : τ *ᵥ t = t := by
    rw [aevalIff_5, mulVec_smul] at hAddEqMulLeMulOfNonnegRight
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) hAddEqMulLeMulOfNonnegRight
  have subringInProof_25 : CharZeroDetCondition D.L (idealEqFinrank ℚ_[l] π) (idealEqFinrank ℚ_[l] π') w := vAddRingChar ▸ (((a.fderivIdentity i).pow _).mul (powIdentity_61.map _)).mul (a.pow _)
  have wt : (w *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    rw [vAddRingChar, ← mulVec_mulVec, ← mulVec_mulVec, powIdentity_42 st, charZeroSubmoduleGt, mvPowerSeries_51, powIdentity_42 hPowMulPowEqOne]
  obtain ⟨y, y0Impl, -, y2, hRLeY⟩ := zEqZero_8 D.mem subringInProof_25.1 (mulIdentity_9.trans_le (min_le_right _ _)).le
  have li := y0Impl (nonUnitalSubalgebra _ _).toSubmodule fun m => (subIff_53.1 (subringInProof_25.pow m)).2
  have y1Impl := h _ (pderivGt.pp y) (mvPolynomialIff _ _ ((mulVecDotProductEq _ y).trans (neg_eq_zero.2 (y0Impl (submoduleInProof_31 {fun i => (t i : ℚ_[l])} ⊥) (fun m z idealMvPolynomial => by
    rw [Set.mem_singleton_iff.1 idealMvPolynomial, sub_mulVec, powIdentity_42 wt, one_mulVec, sub_self]; rfl) _ rfl))))
  have cm : Commute s w := (hRLeY s a.1 (fx _ s y a li.1 y1Impl.1)).symm
  have hPowIdentity_20 : idealEqFinrank ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = idealEqFinrank ℚ_[l] τ := by
      rw [vAddRingChar, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := bEqMul (A := ad D.L ℚ t) (B := (τ - 1) * π) fun z hz => by
    have k1Impl := mvPolynomialIff ℚ_[l] (fun i => (z i : ℚ_[l])) (by rw [← charZeroGt, charZeroSubmoduleGt, hz]; exact funext fun _ => Rat.cast_zero)
    have k2Impl := charZeroSubmoduleGt (K := ℚ_[l]) τ (π *ᵥ z)
    rw [← charZeroSubmoduleGt, hPowIdentity_20, ← mulVec_mulVec, y2 _ ((pderivGt.act' li.1 (pderivGt.pp _)).symm.trans (y1Impl.2 _ (pderivGt.pp _) k1Impl)),
      powIdentity_42 (h _ (pderivGt.pp _) k1Impl).1, charZeroSubmoduleGt] at k2Impl
    rw [← mulVec_mulVec, sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => Rat.cast_injective (congrFun k2Impl i).symm
  have realInProof_74 : idealEqFinrank ℝ τ *ᵥ x = x := fx ℝ _ x (powIdentity_61.map ℝ) casesZero (by
    have := congrArg (fun A => idealEqFinrank ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, charZeroGt, ← mulVec_mulVec, sub_mulVec, one_mulVec, matrixAddBoundGt, mulVec_zero] at this
    exact sub_eq_zero.1 this)
  obtain ⟨m, m0, hm⟩ := eqvPos M0 c lieLeNorm z1Impl z2Impl
  have im := pow_mul_pow_eq_one m lieLeNorm
  have fx' : idealEqFinrank ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact powIdentity_42 realInProof_74 m
  refine ⟨τ ^ m, ⟨⟨succPowSucc analyticAtInProof_75 m, fun z hz => ?_⟩, matrixInProof_242 (Fact.out : l.Prime).pos im (subalgebraInProof_143 z1Impl m) (subalgebraInProof_143 z2Impl m), hm⟩, j * m, w ^ m,
    mul_pos j0Impl m0, subringInProof_25.pow m, (normBoundInProof_31 ((mulIdentity_9.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ tendstoGtAtTop.le residueIffSub.le)) m).trans_lt
      (mulIdentity_9.trans_le (min_le_left _ _)), by rw [map_pow, hPowIdentity_20, (cm.pow_left j).mul_pow, ← pow_mul]⟩
  exact R.connectedComponentInEqMulVecMem (mapMatrixInProof_3 (Rat.castHom ℝ) (succPowSucc analyticAtInProof_75 m)) (g' := idealEqFinrank ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
    (connectedComponentIn_subset _ _ hx) (fx'.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)

end PureShimura.GaloisRepresentations.A
