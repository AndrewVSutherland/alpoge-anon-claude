import P.PadicFrobeniusMethod.EtaleChartHenselLifting.ProveClosedDistanceConstraints
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubmoduleSubmonoidEnd
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesExpand
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.DualNumberSModEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.MatrixDetCondition
open Matrix PadicFrobenius PadicFrobenius.K PadicFrobenius.A PadicFrobenius.FrobeniusMatrices Dt
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank DisjointRenamingCondition submoduleInProof_49 MvPolynomialSubringCondition)

theorem centerInvariant {n l m : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ} {A : Type} [CommRing A] (G : PadicFrobenius.FrobeniusMatrices.TwoFamGenSymData H μ A) {Γ c Γ' c' X : FlipCondition n A} {q r t : A} {u v : Fin m → A}
    {Y : Fin m → MatrixMvPolynomialCondition n A} (lw : Fin m → Fin n) (hl : ∀ j, H.wt (lw j) ⬝ᵥ μ < 0) (flipCondition : IsUnit (of fun i j => Y i (lw j)).det)
    (h1 : Γ' + Γ * X = ad H.L A (∑ j, u j • Y j) * Γ) (h2 : c' + c * t • X = ad H.L A (∑ j, v j • Y j) * c) (h : q • Γ = r • c)
    (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ Γ) (f1 : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ Γ') (f2 : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ c') (un : IsUnit (q • Γ).det) : t • u = v ∧ q • t • Γ' = r • c' := by
  have E : ad H.L A (∑ j, (t • u - v) j • Y j) * q • Γ = q • t • Γ' - r • c' := by
    have : ∑ j, (t • u - v) j • Y j = t • ∑ j, u j • Y j - ∑ j, v j • Y j := by
      simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_assoc]
    rw [this, L.subIdentity, L.matrixMapSmulEq, sub_mul, smul_mul_assoc, mul_smul_comm, ← h1, h, mul_smul_comm, ← h2, smul_add r, ← smul_mul_assoc, ← h]
    simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_comm t q]
    abel
  have F : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (q • t • Γ' - r • c') := fun i j k => by simp [f1 i j k, f2 i j k]
  rw [← E] at F
  have s := G.mvPolynomialInProof_9 (blockTriangularIff.1 (aIdentityAddMem (fun i j k => by simp [f i j k]) un.isRegular F))
  have z : t • u - v = 0 := vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 flipCondition) (Eq.trans (funext fun j => by_contra fun k =>
    (hl j).not_ge (s (lw j) fun z => k ((Finset.sum_apply _ _ _).symm.trans z))) (zero_vecMul _).symm)
  rw [z] at E
  exact ⟨sub_eq_zero.1 z, sub_eq_zero.1 (E.symm.trans (by simp [L.valueEqZero]))⟩
def mkToLinearMap {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (d : Derivation R A A) : KillKillData A :=
  .mk' d.toLinearMap.toAddMonoidHom.toIntLinearMap d.leibniz
theorem subIff_2 {n l m : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R] (s : A →+* B) (x : R →+* A) (u : Fin m → A)
    (Y : Fin m → MatrixMvPolynomialCondition n R) : (ad H.L A (∑ j, u j • fun r => x (Y j r))).map s = ad H.L B (∑ j, s (u j) • fun r => s.comp x (Y j r)) :=
  (algebraMapIdentity_2 s _).symm.trans (congrArg _ (funext fun r => by simp [Finset.sum_apply]))
variable {D : Dt} {𝒞 : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D 𝒞 p} {L N k : ℕ} {a a' : MvPolynomialTotalDegreeCondition e L}
  {S B A : Type} [CommRing S] [CommRing B] [CommRing A] {𝓗 : Set (FlipCondition D.n ℚ)} (ι : a.R →+* B) (ι' : a'.R →+* B) {ω : B} {ζ : e.w.V} (c : FlipCondition e.s.N B)
  (x : a.R →+* S) (x' : a'.R →+* S) (Γ : FlipCondition e.s.N S)
theorem filterInProof_4 {g : FlipCondition e.s.N A} : matrixInProof_3.AddSubgroupMonoEqZeroOfNegEqZeroOf g ↔ AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ g := forall₂_congr fun i j => imp_congr_left (by
  have := e.hH.2.2 i
  have := e.hH.2.2 j
  rw [Fin.lt_def]
  omega)
theorem differentialEqAevalAeval (m : a ∈ e.𝒜 L) (h : IsRegularIsAdicCompleteCondition p S) (δ : KillKillData S) (f) : δ (x f) = ∑ j, δ (x (a.t j)) * x (a.d j f) :=
  have := h.2
  let ⟨_, l⟩ := submoduleInProof_18.existsMatrixLift e m
  FrobeniusLifts.Et.differentialEqAevalAeval (submoduleInProof_18.phiReplace e m l).etaleLam (Ideal.mem_span_singleton_self (p : S)) (δ := δ.toLinearMap.toAddMonoidHom.comp x)
    (fun f g => (congrArg δ (map_mul x f g)).trans (δ.leibniz _ _)) a.dt f
variable (N k) in
def MvPolynomialValuationCondition (s : S →+* A) (β : B →+* A) : Prop := s.comp x = β.comp ι ∧ s.comp x' = β.comp ι' ∧
  (p : A) ^ k • Γ.map s = (p : A) ^ N • c.map β ∧ IsUnit (p : A) ∧ IsUnit (s Γ.det)
variable {ι ι' c x x' Γ}
theorem polynomialIdentity_2 (T : submoduleInProof_49 a a' 𝓗 B ι ι' ω ζ k c) (G : PadicFrobenius.FrobeniusMatrices.TwoFamGenSymData e.H e.μ a.R) (m : a ∈ e.𝒜 L) (m' : a' ∈ e.𝒜 L) (h : IsRegularIsAdicCompleteCondition p S) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ Γ)
    (g : dualNumber a a' x x' Γ) (δ : KillKillData S) (i) (t : ∀ j, δ (x (a.t j)) = if i = j then 1 else 0) {s : S →+* A} {β}
    (o : MvPolynomialValuationCondition N k ι ι' c x x' Γ s β) : ∃ (j : ℕ) (d : KillKillData B), MvPolynomialValuationCondition N k ι ι' c x x' Γ (evalIdentity_3 s (p ^ j) δ) (evalIdentity_3 β 1 d) := by
  obtain ⟨j, d, d1, d2, d3⟩ := T.aevalEqPolynomial i
  obtain ⟨oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18⟩ := o
  have h1 := congrArg s.mapMatrix (g (.id _) (.id _) δ)
  have h2 := congrArg β.mapMatrix d3
  rw [← e.hH.2.1, PureShimura.L.matrixMapSmulEq] at h2
  simp only [padicAlgCl.subMemSubmodule, t, map_add, map_mul, RingHom.mapMatrix_apply, subIff_2, aevalEquivEqMinpoly, ← powBoundInProof] at h1 h2
  simp only [apply_ite s, map_one, map_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, oneMemPow] at h1
  rw [← algebraMapIdentity_2] at h2
  have flipCondition := a'.flipCondition.map (s.comp x')
  rw [RingHom.map_det] at flipCondition
  obtain ⟨k1Impl, k2Impl⟩ := centerInvariant (G.map (β.comp ι)) (Y := fun j r => s.comp x' (a'.A j r)) (fun j => (e.s.low j).1) (fun j => by
      have := e.hH.2.2 (e.s.low j).1
      rw [(e.s.low j).2] at this
      simp at this
      omega) flipCondition h1 h2 oneBound (kerRange f s) (fun i j l => by simp [f i j l])
    (fun i j l => by simp [filterInProof_4.1 T.lie.1 i j l]) (by
      rw [det_smul]
      rw [RingHom.map_det] at powBoundInProof_18
      exact ((mulBoundInProof_4.pow _).pow _).mul powBoundInProof_18)
  have q1Impl := RingHom.congr_fun oneMemPow
  have q2Impl := RingHom.congr_fun powBoundInProof
  have q3Impl := congrFun k1Impl
  simp only [RingHom.comp_apply, Pi.smul_apply, smul_eq_mul] at q1Impl q2Impl q3Impl
  refine ⟨j, d, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_, RingHom.ext fun r => TrivSqZeroExt.ext ?_ ?_,
    Matrix.ext fun u v => TrivSqZeroExt.ext ?_ ?_, TrivSqZeroExt.isUnit_iff_isUnit_fst.2 mulBoundInProof_4,
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rwa [evalIdentityIdentity])⟩
  · simp [evalIdentityIdentity, q1Impl]
  · simp [evalIdentityEqMul, differentialEqAevalAeval x m h δ r, t, d1, q1Impl]
  · simp [evalIdentityIdentity, q2Impl]
  · simp only [RingHom.comp_apply, evalIdentityEqMul, differentialEqAevalAeval x' m' h δ r, d2 r, map_sum, map_mul, Finset.mul_sum, ← mul_assoc, q2Impl, q3Impl, one_mul, mul_comm]
  · simpa [evalIdentityIdentity] using congrFun₂ oneBound u v
  · simpa [evalIdentityIdentity, evalIdentityEqMul] using congrFun₂ k2Impl u v
open MvPowerSeries in
theorem ballEval (elimBound : SubringCountableCondition) : PolynomialMvPowerSeriesCondition := fun D 𝒞 g _ => (algebIdentity g.hH.1).imp fun c h => ⟨h.1, by
  rintro p _ e rfl l M countableMvPolynomial a m a' m' N κ
  have := (e.matrixInProof_50.phi _ a m).1
  have := a.tendstoGtCompletion
  have := mvPolynomialEqAdjoin a.aevalMemSubmodule_2
  have := (e.w.V.subtype.comp e.ι).charZero
  by_cases n : ∃ α₀, SubfieldCoprimeCondition (3 * M) (matrixInProof_10 p α₀) κ
  swap
  · exact ⟨1, one_ne_zero, fun α _ _ _ _ _ _ _ t => (n ⟨α, t.2.1⟩).elim⟩
  obtain ⟨α₀, g⟩ := n
  obtain ⟨B, _, ι, ι', ω, ζ, k, c, T⟩ := e.matrixInProof_50.tg M countableMvPolynomial a m a' m' (2 * N) False α₀
  obtain ⟨P, P0, hP⟩ := starRingEndEqPadicAlgCl ι (Sum.elim (ι' ∘ a'.t) fun l : _ × _ => c l.1 l.2) (Sum.elim 1 fun _ => p ^ k) (Sum.elim 1 fun _ => p ^ (2 * N))
    (Sum.rec (fun _ => one_ne_zero) fun _ => (a.aevalMemSubmodule_2.pow k).ne_zero)
    (Sum.rec (fun l => (T.alg _ (.inl ⟨l, rfl⟩)).1) fun l => (T.alg _ (.inr ⟨l.1, l.2, rfl⟩)).1)
  refine ⟨P, P0, fun α y x x' Γ ht f fl ⟨t1, t2, E, E', o, o', t⟩ => ?_⟩
  obtain ⟨c', c1, c2⟩ := powIdentity_180 (k := k) t
  obtain ⟨z, -, z1Impl, z2Impl, rfl⟩ := (T.pts _ _ c').2 ⟨α, (idealInclusion (logDiscrNonneg countableMvPolynomial) g).2 ⟨t1, t2, False.elim⟩, y, E, E', o, o', c1⟩
  have b : MvPolynomialValuationCondition (2 * N) k ι ι' c x x' Γ (e.w.V.subtype.comp (e.ι.comp constantCoeff)) (e.w.V.subtype.comp z) :=
    ⟨congrArg e.w.V.subtype.comp z1Impl.symm, congrArg e.w.V.subtype.comp z2Impl.symm, c2.symm, (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero).isUnit,
      by rw [RingHom.map_det]; exact isUnitIdentity o' t1 t⟩
  have v := @valuationBound_4 e.W _ (Fin e.s.m) _ _ (fun u => ∀ (A : Type) [CommRing A] (s : _ →+* A) β, MvPolynomialValuationCondition (2 * N) k ι ι' c x x' Γ s β → s u = 0)
    (fun u h => Subtype.ext (Subtype.ext (h ℂ _ _ b))) fun u i hu A _ s β o => by
    obtain ⟨j, d, o'⟩ := polynomialIdentity_2 T ((h.2 p _ mvPolynomialIsHomogeneous l (submoduleInProof_18.eNNRealLeMul e.tosubmoduleInProof_7)).2 _ _ a.tendstoGtCompletion (Ideal.mem_span_singleton_self _)) m m'
      (MvPowerSeriesSliceCondition.mvPolynomialIdentity_6 (elimBound.2 p e.toLoc).2.1) f fl (mkToLinearMap (pderiv i)) i (fun j => by
        obtain ⟨c, h⟩ := ht j
        show pderiv i _ = _
        simp [h, pderiv_X, Pi.single_apply, eq_comm]) o
    exact (o.2.2.2.1.pow j).mul_right_eq_zero.1 ((evalIdentityEqMul s _ (mkToLinearMap (pderiv i)) u).symm.trans (congrArg TrivSqZeroExt.snd (hu _ _ _ o')))
  refine ⟨fun i => v fun A _ s β o => ?_, fun i j => v fun A _ s β o => ?_⟩ <;> rw [Polynomial.hom_eval₂, o.1]
  · exact hP (.inl i) A β _ (congrArg _ (RingHom.congr_fun o.2.1 _))
  · exact hP (.inr (i, j)) A β _ (by simpa using congrFun₂ o.2.2.1 i j)⟩

end PureShimura.PadicEtaleCharts.MatrixDetCondition
