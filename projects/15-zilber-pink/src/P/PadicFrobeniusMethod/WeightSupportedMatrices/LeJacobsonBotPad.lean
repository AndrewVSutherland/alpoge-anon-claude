import P.PadicFrobeniusMethod.FrobeniusLiftConnections.DualNumberSModEq
import P.PadicFrobeniusMethod.SenTheory.MvPowerSeriesX
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPolynomialPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.FrobeniusLifts
open Matrix Filter PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l m m' m'' p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ Λ' : ChevalleyGroups.LtImpl l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : HasDerivAtCondition n m R} {b : HasDerivAtCondition n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : FlipCondition n A} {u : Fin m → A}

variable (p H Λ a) in
structure PadEtaleLamValuationBoundLeData : Prop where
  pad : IsRegularIsAdicCompleteCondition p R
  etaleLam : Et p a.t
  dt : ∀ i j, a.d i (a.t j) = if i = j then 1 else 0
  sub : ∀ i c, a.A i c ≠ 0 → H.wt c ∈ Λ
  evalEqZero_7 : ∀ i j c, a.d i (a.A j c) - a.d j (a.A i c) = (ad H.L R (a.A i) *ᵥ a.A j) c
theorem valuationBound_17 (h : a.SubringLamCondition p H μ Λ) : PadEtaleLamValuationBoundLeData p H Λ a := ⟨h.pad.1, h.etaleLam, h.dt, h.sub, h.evalEqZero_7⟩
theorem sumIdentity_176 (c : Fin m → A) : ad H.L A (∑ j, c j • fun r => x (a.A j r)) = ∑ j, c j • (ad H.L R (a.A j)).map x := by
  simp only [L.sumIdentity_2, L.matrixMapSmulEq, ← algebraMapIdentity_2]; rfl
theorem elimMono_2 (f : A →+* A') {I' : Ideal A'} (l : I ≤ I'.comap f) (h : PrimrecPrimrecRelCondition H a I x x' Y) :
    PrimrecPrimrecRelCondition H a I' (f.comp x) (f.comp x') (Y.map f) := ⟨fun r => by simpa using l (h.1 r), h.2.elim fun q h =>
  ⟨f ∘ q, fun J => by simpa using congrArg f (h.1 J), fun k => (h.2 k).mono fun N t i j => by
    simpa [Matrix.sum_apply] using Ideal.le_comap_pow f k (Ideal.pow_right_mono l k (t i j))⟩⟩
theorem flatInProof_2 {c : HasDerivAtCondition n m'' R''} {d : KillKillData A} {y z} (h : MvPowerSeriesLiftCondition H a b d x y Y) (k : MvPowerSeriesLiftCondition H b c d y z Y') :
    MvPowerSeriesLiftCondition H a c d x z (Y' * Y) := by
  rw [MvPowerSeriesLiftCondition, addSubgroupLam.mulEqAdd_6, ← mul_assoc, ← k, add_mul, mul_assoc Y' _ Y, ← h, mul_add, add_assoc, mul_assoc]
theorem spanInProof_3 {φ : A →+* A} {ψ : R →+* R} (h : Lift p φ) (k : Lift p ψ) : distLeAdd (.span {(p : A)}) (x.comp ψ) (φ.comp x) :=
  fun f => by simpa using sub_mem (h (x f)) (Ideal.mem_span_singleton.2
    (by simpa using map_dvd x (Ideal.mem_span_singleton.1 (k f))) : x (ψ f) - x f ^ p ∈ _)
theorem atomBound (f : A →+* A') : Ideal.span {(p : A)} ≤ (Ideal.span {(p : A')}).comap f :=
  (Ideal.span_singleton_le_iff_mem _).2 (by simp)
theorem spanInProof_2 (hp : p.Prime) (o : p ≠ 2) (h : IsRegularIsAdicCompleteCondition p A) : RangeIsAlgClosedCondition p (.span {(p : A)}) (p : A) := by
  have := h.2
  obtain ⟨q, hq⟩ := pderivEqTotalDegree hp (Ideal.mem_span_singleton_self (p : A)) o
  exact ⟨h.1, h.1, h.2, Ideal.mem_span_singleton_self _, Ideal.mem_span_singleton_self _, q, fun j => (hq j).1,
    fun j => Ideal.mem_span_singleton.2 ((dvd_pow_self _ (by omega)).trans (hq _).2), fun k =>
      (eventually_ge_atTop (2 * k)).mono fun j l => by
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (pow_dvd_pow _ (by omega)).trans (hq j).2⟩
def valuationBound_13 (hp : p.Prime) (h : RangeIsAlgClosedCondition p I π) : filterInProof A :=
  have := h.2.2.1
  isAdicCompleteIdeal_4 hp h.2.2.2.1 h.1 h.2.1 h.2.2.2.2.2.choose_spec.1 h.2.2.2.2.2.choose_spec.2.2
namespace PadEtaleLamValuationBoundLeData
variable (o : PadEtaleLamValuationBoundLeData p H Λ a)
include o
theorem differentialEqAevalAeval [IsHausdorff I A] (idealValuationSubring : (p : A) ∈ I) (δ : KillKillData A) (f : R) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  o.etaleLam.differentialEqAevalAeval idealValuationSubring (δ := δ.toLinearMap.toAddMonoidHom.comp x) (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) o.dt f
def distBound_5 : addSubgroupLam R (Fin n) m where
  d := a.d
  B i := ad H.L R (a.A i)
  mvPolynomialNeAeval i j f := have := o.pad.2
    sub_eq_zero.1 ((o.differentialEqAevalAeval (x := .id R) (Ideal.mem_span_singleton_self _) ⁅a.d i, a.d j⁆ f).trans (by
      simp [Derivation.commutator_apply, o.dt, apply_ite (a.d _)]))
  evalEqZero_7 i j := by
    have e : ∀ i j, (ad H.L R (a.A j)).map (a.d i) = ad H.L R (a.d i ∘ a.A j) := fun i j => by
      ext; simp [sumIdentity_18, mul_comm]
    rw [e, e, add_comm _ (ad H.L R (a.A i) * _), ← sub_eq_sub_iff_add_eq_add, ← L.subIdentity, ← L.mulIdentity_3]
    exact congrArg _ (funext (o.evalEqZero_7 i j))
theorem elimIdentity_2 : ∀ w, PadicFrobenius.supportMemIdeal H a w = o.distBound_5.supportMemIdeal w
  | [] => rfl
  | i :: w => by rw [PadicFrobenius.supportMemIdeal, elimIdentity_2 w]; rfl
theorem flat_map [IsHausdorff I A] (idealValuationSubring : (p : A) ∈ I) {η : R' →+* R} {Γ : FlipCondition n R}
    (h : ∀ i, MvPowerSeriesLiftCondition H a b (a.d i) (.id R) η Γ) (d : KillKillData A) : MvPowerSeriesLiftCondition H a b d x (x.comp η) (Γ.map x) := by
  simp only [MvPowerSeriesLiftCondition, sumIdentity_176, RingHom.id_apply, o.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, RingHom.coe_id, Matrix.map_id] at h ⊢
  rw [show (Γ.map x).map d = ∑ j, d (x (a.t j)) • (Γ.map (a.d j)).map x by
    ext i j; simpa [Matrix.sum_apply] using o.differentialEqAevalAeval idealValuationSubring d _, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [mul_smul_comm, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add x), h, RingHom.comp_apply,
    o.differentialEqAevalAeval idealValuationSubring d (η _), Finset.sum_smul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_mul, ← smul_mul_assoc]
  congr 1; ext i j; simp [Matrix.sum_apply, Finset.mul_sum, mul_assoc]
theorem subgroupEquiv_2 (F : filterInProof A) : DerivationSubmoduleDiagonalCondition H Λ (o.distBound_5.Y F x u) := by
  have j : ∀ w, submoduleAddSubmonoid H Λ (o.distBound_5.supportMemIdeal w) := fun w => by
    induction w with
    | nil => exact isUnitOneDiagonal.2
    | cons i w ih => exact submoduleAddSubmonoid.add (fun r s e => ih r s fun z => e ((congrArg (a.d i) z).trans (map_zero _)))
                      (ih.mul (submoduleInProof_32.ad (o.sub i)) fun _ s _ t => add_mem s t)
  have s : ∀ (B : Type) [CommRing B] (M : FlipCondition n B) k, ∑ l, M l k • idealEqTop (H.L.c l) = ad H.L B (M *ᵥ Pi.single k 1) :=
    fun B _ M k => by simp [ad]
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse ((o.distBound_5.castGtDistinct o.dt (-u)).2.symm.trans
    (by rw [add_neg_cancel, addSubgroupLam.oneIdentity_7]))), fun v => ?_⟩, fun r c e =>
    by_contra fun z => e ((o.distBound_5.prodSingleGt F x u r c).trans ((congrArg (F.S u) (funext fun J => (congrArg x
      (by_contra fun t => z (j _ r c t))).trans (map_zero x))).trans (map_zero _)))⟩
  have := o.distBound_5.mulEqSum_9 F x u H.L.c fun i k => by
    rw [s, ← show ad H.L R (Pi.single k 1) = idealEqTop (H.L.c k) by simp [ad, Pi.single_apply]]; exact (L.mulIdentity_3 _ _).symm
  simp only [s] at this
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum, L.sumIdentity_2, Finset.sum_mul]
  simp only [mulVec_smul, L.matrixMapSmulEq, smul_mul_assoc, ← this]
  simp only [ad, Finset.mul_sum, mul_smul_comm]
variable (hp : p.Prime) (h : RangeIsAlgClosedCondition p I π)
include hp h
theorem centerInvariant (minpolyIdentity : distLeAdd I x x') (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i) :
    o.distBound_5.idealSpan_4 (valuationBound_13 hp h) x u = x' ∧ ∀ Y, PrimrecPrimrecRelCondition H a I x x' Y ↔ Y = o.distBound_5.Y (valuationBound_13 hp h) x u := by
  have := h.2.2.1
  have q : ∀ J, (∏ i, (J i).factorial) • ((valuationBound_13 hp h).co J * filterInProof.finsuppAntidiagIffDegree u J) = ∏ i, (x' (a.t i) - x (a.t i)) ^ J i := fun J => by
    rw [← smul_mul_assoc, filterInProof.hcoImpl, ← Finset.prod_pow_eq_pow_sum, filterInProof.finsuppAntidiagIffDegree, ← Finset.prod_mul_distrib]
    simp only [hu, add_sub_cancel_left, mul_pow]; rfl
  have t : ∀ k, ∀ᶠ N in atTop, ChevalleyGroups.ForAllDataStdCondition (I ^ k) (o.distBound_5.Y (valuationBound_13 hp h) x u) (∑ J ∈ Fintype.piFinset fun _ => Finset.range N,
      ((valuationBound_13 hp h).co J * filterInProof.finsuppAntidiagIffDegree u J) • (PadicFrobenius.supportMemIdeal H a (matrixNeNatAbs J)).map x) := fun k => eventually_all.2 fun i => eventually_all.2 fun j =>
    ((tendsto_atTop_finset_of_monotone (fun _ _ l => Fintype.piFinset_subset _ _ fun _ => Finset.range_mono l) fun J =>
      ⟨∑ i, J i + 1, Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))⟩).eventually
      ((valuationBound_13 hp h).SubringCoeffCondition u (fun J => x (o.distBound_5.supportMemIdeal (matrixNeNatAbs J) i j)) k)).mono fun N e => by
        simpa only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, addSubgroupLam.prodSingleGt, o.elimIdentity_2, smul_eq_mul,
          mul_assoc] using! e
  refine ⟨o.etaleLam.ext h.2.2.2.1 (fun f => by
    simpa using sub_mem (I.mem_of_dvd ((o.distBound_5.idealSpanDvdSub (valuationBound_13 hp h) x u).1 f) h.2.2.2.2.1) (minpolyIdentity f))
    fun i => (o.distBound_5.idealSpanEqAdd _ x u o.dt i).trans (hu i).symm, fun Y => ⟨fun ⟨_, q', e, s⟩ => ?_, fun e => e ▸ ⟨minpolyIdentity, _, q, t⟩⟩⟩
  obtain rfl : q' = _ := funext fun J => (valuationBound_13 hp h).addIdentity_21 (Finset.prod_ne_zero_iff.2 fun i _ => (J i).factorial_ne_zero)
    ((e J).trans (q J).symm)
  exact Matrix.ext fun i j => sub_eq_zero.1 (cEqZero (I := I) fun k => ((s k).and (t k)).exists.elim fun N c =>
    (congrArg (· ∈ I ^ k) (sub_sub_sub_cancel_right _ _ _)).mp (sub_mem (c.1 i j) (c.2 i j)))
theorem keyImpl (minpolyIdentity : distLeAdd (.span {π}) x x') : ∃ u, (∀ i, x' (a.t i) = x (a.t i) + π * u i) ∧
    o.distBound_5.idealSpan_4 (valuationBound_13 hp h) x u = x' ∧ ∀ Y, PrimrecPrimrecRelCondition H a I x x' Y ↔ Y = o.distBound_5.Y (valuationBound_13 hp h) x u := by
  choose u hu using fun i => Ideal.mem_span_singleton.1 (minpolyIdentity (a.t i))
  exact ⟨u, fun i => eq_add_of_sub_eq' (hu i), o.centerInvariant hp h (fun f => (Ideal.span_singleton_le_iff_mem _).2 h.2.2.2.2.1 (minpolyIdentity f))
    fun i => eq_add_of_sub_eq' (hu i)⟩
variable (minpolyIdentity : distLeAdd (.span {π}) x x')
include minpolyIdentity
theorem existsValuationBoundX : ∃! Y, PrimrecPrimrecRelCondition H a I x x' Y := (o.keyImpl hp h minpolyIdentity).elim fun _ k => ⟨_, (k.2.2 _).2 rfl, fun _ => (k.2.2 _).1⟩
variable (t : PrimrecPrimrecRelCondition H a I x x' Y)
include t
theorem subalgebraIdeal : DerivationSubmoduleDiagonalCondition H Λ Y ∧ ∀ i j, π ∣ (Y - 1) i j := (o.keyImpl hp h minpolyIdentity).elim fun u k => (k.2.2 _).1 t ▸
  ⟨o.subgroupEquiv_2 _, (o.distBound_5.idealSpanDvdSub (valuationBound_13 hp h) x u).2⟩
theorem xInProof_3 (md' : distLeAdd (.span {π}) x' x'') (t' : PrimrecPrimrecRelCondition H a I x' x'' Y') : PrimrecPrimrecRelCondition H a I x x'' (Y' * Y) := by
  obtain ⟨u, a1, rfl, a2⟩ := o.keyImpl hp h minpolyIdentity
  obtain ⟨v, b1Impl, -, b2Impl⟩ := o.keyImpl hp h md'
  refine ((o.centerInvariant hp h (u := u + v) (fun f => by simpa using add_mem (t'.1 f) (t.1 f)) fun i => ?_).2 _).2 ?_
  · rw [b1Impl, a1, Pi.add_apply, mul_add, add_assoc]
  · rw [(a2 _).1 t, (b2Impl _).1 t', (o.distBound_5.castGtDistinct o.dt v).2]
theorem mulIdentity_154 (o' : PadEtaleLamValuationBoundLeData p H Λ' b) {η : R' →+* R} {Γ : FlipCondition n R} (fl : ∀ i, MvPowerSeriesLiftCondition H a b (a.d i) (.id R) η Γ)
    (t' : PrimrecPrimrecRelCondition H b I (x.comp η) (x'.comp η) Y') : Y' * Γ.map x = Γ.map x' * Y := by
  obtain ⟨v, b1Impl, -, b2Impl⟩ := o'.keyImpl hp h (x := x.comp η) (x' := x'.comp η) fun f => minpolyIdentity (η f)
  obtain ⟨u, -, rfl, a2⟩ := o.keyImpl hp h minpolyIdentity
  have := o.pad.2
  rw [(a2 _).1 t, (b2Impl _).1 t']
  exact (o.distBound_5.contDiffAtEqFderiv_2 o'.distBound_5 η (fun k => η (b.t k)) (fun i => o'.differentialEqAevalAeval (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => by simpa [MvPowerSeriesLiftCondition, sumIdentity_176, o.dt] using! fl i) b1Impl).2
theorem keyMinpolyIdentity {d : KillKillData A} (c : d π = 0) (l : ∀ k, ∀ z ∈ I ^ k, d z ∈ I ^ k) : MvPowerSeriesLiftCondition H a a d x x' Y := by
  obtain ⟨u, a1, rfl, a2⟩ := o.keyImpl hp h minpolyIdentity
  have := h.2.2.1
  rw [MvPowerSeriesLiftCondition, (a2 _).1 t, (o.distBound_5.idealSpanIdentity_14 ⟨c, l⟩ (o.differentialEqAevalAeval h.2.2.2.1 d)).2, sumIdentity_176, sumIdentity_176]
  simp only [a1, map_add, d.leibniz, c, smul_zero, add_zero]
  exact sub_add_cancel _ _
theorem sumIdentity_686 {𝔟 : Ideal A} {k : ℕ} (l : I ^ k ≤ 𝔟) (hu : ∀ i, x' (a.t i) = x (a.t i) + π * u i)
    (s : ∀ i j, ∀ r ∈ I, r * (u i * u j) ∈ 𝔟) : (∀ f, ∃ e ∈ 𝔟, x' f = x f + π * (∑ j, u j * x (a.d j f) + e)) ∧
      ∃ e : FlipCondition n A, (∀ i j, e i j ∈ 𝔟) ∧ Y = 1 + π • (ad H.L A (∑ j, u j • fun r => x (a.A j r)) + e) := by
  obtain ⟨rfl, a2⟩ := o.centerInvariant hp h t.1 hu
  rw [(a2 _).1 t, sumIdentity_176]
  exact o.distBound_5.idealSpanEqSum (valuationBound_13 hp h) x u l fun i j K r e =>
    s i j r ((valuationBound_13 hp h).rMembership_6 h.2.2.2.2.1 h.2.2.2.2.2.choose_spec.2.1 i j K r e)
end PadEtaleLamValuationBoundLeData
theorem idealMembership_6 (d : KillKillData A) (k : ℕ) : ∀ z ∈ Ideal.span {(p : A)} ^ k, d z ∈ Ideal.span {(p : A)} ^ k := by
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro _ ⟨z, rfl⟩
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem low (h : ∀ i j, π ∣ (Y - 1) i j) (i j : Fin n) (l : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : π ∣ Y i j := by
  simpa [one_apply_ne (ne_of_apply_ne (H.wt · ⬝ᵥ μ) l.ne)] using h i j

theorem idealSpan_4 : PointsUniformCondition := fun _ _ H s => (algebIdentity s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h minpolyIdentity => by
  have o := valuationBound_17 ok
  refine ⟨o.existsValuationBoundX hp h minpolyIdentity, fun Y t => ?_⟩
  obtain ⟨b1Impl, b2Impl⟩ := o.subalgebraIdeal hp h minpolyIdentity t
  have := h.2.2.1
  exact ⟨b1Impl, fun i j => Ideal.mem_span_singleton.2 (b2Impl i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).existsUnivIdentityConvLhs h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) b1Impl (low (e ▸ b2Impl)), fun _ _ => o.xInProof_3 hp h minpolyIdentity t⟩⟩
theorem contDiffAtEqFderiv_2 : MatrixConditionMatrixCondition := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ amInProof fl _ _ _ _ _ _ h minpolyIdentity t =>
  (valuationBound_17 ok).mulIdentity_154 hp h minpolyIdentity t (valuationBound_17 amInProof) fl⟩
theorem flatStarIdentity (h : a.SubringLamCondition p H μ Λ) (i : Fin m) : MvPowerSeriesLiftCondition H a a (a.d i) (.id R) a.φ a.G := by
  simpa [MvPowerSeriesLiftCondition, h.dt] using h.flat i
theorem starIdentity_3 : MvPolynomialSubringCondition_2 := fun _ _ H s => (algebIdentity s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa natDegreeEqQ => by
  have o := valuationBound_17 ok
  have h := spanInProof_2 hp (by have := (g.2 p μ hp l w).1; omega) pa
  have minpolyIdentity := fun x : R →+* A => spanInProof_3 (x := x) natDegreeEqQ ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.existsValuationBoundX hp h (minpolyIdentity x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨b1Impl, b2Impl⟩ := o.subalgebraIdeal hp h (minpolyIdentity x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).existsUnivIdentityConvLhs h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) b1Impl (low b2Impl)
  obtain ⟨k, k1Impl, k2Impl⟩ := ok.wn
  refine ⟨⟨_, addMemIsUnitNonsingInvIff c1 (aevalIdentity_7 k1Impl x), by rw [k2Impl, Matrix.map_mul, derivationSubmoduleIdentity, ← mul_assoc, c2, mul_assoc]⟩, fun d => flatInProof_2
    (o.flat_map h.2.2.2.1 (flatStarIdentity ok) d) (o.keyMinpolyIdentity hp h (minpolyIdentity x) t (d.map_natCast p) (idealMembership_6 d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have prodEqMul : distLeAdd _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.existsValuationBoundX hp h prodEqMul
  have z' := elimMono_2 φ (atomBound φ) z
  have t₃ := o.xInProof_3 hp h prodEqMul t₂ (minpolyIdentity x') t₁
  rw [CommuteIsHomogeneousCondition, mul_assoc, ← o.mulIdentity_154 hp h z.1 z o (flatStarIdentity ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.existsValuationBoundX hp h t₃.1).unique t₃ (o.xInProof_3 hp h (minpolyIdentity x) t z'.1 z')]⟩
theorem PadEtaleLamValuationBoundLeData.existsIdealSpan_2 (o : PadEtaleLamValuationBoundLeData p H Λ a) (hp : p.Prime) (h : RangeIsAlgClosedCondition p I π) (G : TwoFamGenSymData H μ A) (e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ})
    (he : IsUnit (of fun i j => a.A i (e j).1).det) (x : R →+* A) (Z : MatrixMvPolynomialCondition n A) (lo : SubmoduleCondition H μ Λ Z) :
    ∃! x', distLeAdd (Ideal.span {π}) x x' ∧ ∃ Y, PrimrecPrimrecRelCondition H a I x x' Y ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * ex H (π • Z)) := by
  have := h.2.2.1
  have j := IsAdicComplete.le_jacobson_bot I
  have hMemOfDvdIdentity : ∀ {r}, π ∣ r → r ∈ I := fun t => I.mem_of_dvd t h.2.2.2.2.1
  have mv : ∀ (J : Ideal A) (M : FlipCondition n A) v i, (∀ r, M i r * v r ∈ J) → (M *ᵥ v) i ∈ J := fun J M v i t => by
    rw [mulVec, dotProduct]; exact sum_mem fun r _ => t r
  have mvPolynomialInProof_15 : SubmoduleCondition H μ Λ (π • Z) := fun i t => lo i (right_ne_zero_of_mul t)
  have h0 : ∀ i, G.h (e i).1 = 0 := fun i => by_contra fun t => by simpa [show H.wt _ = 0 from G.submoduleInProof_174 _ t] using (e i).2.1
  have minpolyIdentity : ∀ x u, distLeAdd (.span {π}) x (o.distBound_5.idealSpan_4 (valuationBound_13 hp h) x u) := fun x u f =>
    Ideal.mem_span_singleton.2 ((o.distBound_5.idealSpanDvdSub (valuationBound_13 hp h) x u).1 f)
  have k := fun x u => ((o.centerInvariant hp h (fun f => hMemOfDvdIdentity (Ideal.mem_span_singleton.1 (minpolyIdentity x u f))) (o.distBound_5.idealSpanEqAdd _ x u o.dt)).2 _).2 rfl
  have d : ∀ u i, π ∣ (o.distBound_5.Y (valuationBound_13 hp h) x u *ᵥ (G.h + π • Z) - G.h) i := fun u i => by
    rw [show o.distBound_5.Y (valuationBound_13 hp h) x u *ᵥ (G.h + π • Z) - G.h = (o.distBound_5.Y (valuationBound_13 hp h) x u - 1) *ᵥ (G.h + π • Z) + π • Z by
      rw [sub_mulVec, one_mulVec]; abel]
    refine dvd_add ?_ ⟨Z i, rfl⟩
    rw [mulVec, dotProduct]
    refine Finset.dvd_sum fun r _ => Dvd.dvd.mul_right ?_ _
    exact (o.distBound_5.idealSpanDvdSub (valuationBound_13 hp h) x u).2 i r
  choose F hF using fun u i => d u (e i).1
  simp only [Pi.sub_apply, h0, sub_zero] at hF
  have q : ∀ u, AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (o.distBound_5.Y (valuationBound_13 hp h) x u * ex H (π • Z)) ↔ F u = 0 := fun u => by
    have b := addMemIsUnitNonsingInvIff (o.subgroupEquiv_2 (x := x) (u := u) (valuationBound_13 hp h)) (G.submoduleIsUnitIffIsUnitDet mvPolynomialInProof_15)
    have v := fun i => (congrFun ((mulVec_mulVec _ _ _).symm.trans (congrArg _ (G.addIdentity_65 mvPolynomialInProof_15))) _).trans (hF u i)
    refine ⟨fun t => funext fun i => h.2.1.1 ((v i).symm.trans ?_), fun t => G.existsMonicNatDegree b (G.isUnitInProof_17 j ?_) (funext fun i => ?_)⟩
    · simpa only [matrixInProof_40, mulVec_diagonal, (e i).2.1, if_true, one_mul, Pi.zero_apply, mul_zero] using congrFun (G.matrixEqZero_33 t) (e i).1
    · rw [Matrix.map_mul, G.expIdentity_6, show Ideal.Quotient.mk I ∘ (π • Z) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (hMemOfDvdIdentity ⟨_, rfl⟩), show (o.distBound_5.Y (valuationBound_13 hp h) x u).map (Ideal.Quotient.mk I) =
          (1 : FlipCondition _ A).map (Ideal.Quotient.mk I) from Matrix.ext fun r c => Ideal.Quotient.eq.2
            (hMemOfDvdIdentity ((o.distBound_5.idealSpanDvdSub (valuationBound_13 hp h) x u).2 r c))]
      simp [ex, L.valueEqZero, renameEqCoeff, weightProjectionIdempotent]
    · rw [matrixInProof_40, mulVec_diagonal, Pi.zero_apply]
      split_ifs with c
      · refine mul_eq_zero_of_right _ (by_contra fun z => z ?_)
        obtain ⟨r, rfl⟩ : ∃ r, (e r).1 = i := ⟨e.symm ⟨i, c, submoduleAddSubmonoid.valuationStrictBound (U := Λ) b.2 G.submoduleInProof_174 (fun _ s _ t => by
          rwa [Set.mem_singleton_iff.1 t, add_zero]) i z⟩, by simp⟩
        rw [v, t, Pi.zero_apply, mul_zero]
      · exact zero_mul _
  obtain ⟨u, u1, primrecGtUnpair⟩ := polynomialIdentity_7 (I := I) F (L := ((of fun i j => a.A i (e j).1).map x)ᵀ)
    (by rw [det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact he.map x) fun N u z t i => by
      obtain ⟨-, E, e1, e2⟩ := o.sumIdentity_686 hp h (minpolyIdentity _ z) (k (o.distBound_5.idealSpan_4 (valuationBound_13 hp h) x u) z) (𝔟 := I ^ (N + 1)) le_rfl
        (o.distBound_5.idealSpanEqAdd _ _ z o.dt) fun i j r s => by
          rw [pow_succ']; exact Ideal.mul_mem_mul s (Ideal.mul_mem_right _ _ (t i))
      have := hF (u + z) i
      rw [(o.distBound_5.castGtDistinct o.dt z).2, ← mulVec_mulVec, e2, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, hF, Pi.smul_apply,
        smul_eq_mul, ← mul_add] at this
      rw [Pi.sub_apply, Pi.sub_apply, ← h.2.1.1 this, add_sub_cancel_left, add_mulVec, Pi.add_apply, add_sub_right_comm,
        sumIdentity_176, sum_mulVec, Finset.sum_apply, show (((of fun i j => a.A i (e j).1).map x)ᵀ *ᵥ z) i = ∑ r, x (a.A r (e i).1) * z r from rfl,
        ← Finset.sum_sub_distrib]
      refine add_mem (sum_mem fun r _ => ?_) (mv _ _ _ _ fun r => Ideal.mul_mem_right _ _ (e1 _ r))
      rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm _ (z r), ← mul_sub, pow_succ]
      refine Ideal.mul_mem_mul (t r) ?_
      rw [← algebraMapIdentity_2, eq_add_of_sub_eq (rfl : o.distBound_5.Y (valuationBound_13 hp h) x u *ᵥ (G.h + π • Z) - G.h = _), mulVec_add, L.mulVecDotProductEq _ G.h,
        G.submoduleMvPolynomialEq, arithmeticInProof_3, Pi.add_apply, Pi.neg_apply, mulVec_diagonal, (e i).2.1, add_sub_assoc]
      exact add_mem (mv _ _ _ _ fun s => I.mul_mem_left _ (hMemOfDvdIdentity (d u s)))
        (by simpa using hMemOfDvdIdentity (Ideal.mem_span_singleton.1 (minpolyIdentity x u (a.A r (e i).1))))
  refine ⟨_, ⟨minpolyIdentity x u, _, k x u, (q u).2 u1⟩, fun x' ⟨b1Impl, Y, b2Impl, b3Impl⟩ => ?_⟩
  obtain ⟨v, -, rfl, b4Impl⟩ := o.keyImpl hp h b1Impl
  rw [primrecGtUnpair v ((q v).1 ((b4Impl _).1 b2Impl ▸ b3Impl))]
theorem idealIdentity : ValuationConditionInlCondition := fun _ _ H s => (algebIdentity s).imp fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.flipCondition.elim fun e he => (valuationBound_17 ok).existsIdealSpan_2 hp h G e he x, fun _ => G.existsIdealQuotient h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩

end PureShimura.FrobeniusLifts
