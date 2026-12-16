import P.PadicFrobeniusMethod.FrobeniusEigenvalues.DEqSingle
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.TailGt

set_option autoImplicit false
noncomputable section
namespace PureShimura.NumberFieldLamCondition
open Matrix PureShimura.L PureShimura.PadicFrobenius ChevalleyGroups
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)

variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} (σ : Std H)
include σ
theorem mvPolynomialIff {w : FlipCondition n ℂ} (hm : MvPolynomialIsHomogeneousCondition H.L w) {y y' d} (e : w *ᵥ y = y') (c : y ∈ submoduleInProof_108 H ℂ {0}) (a : ad H.L ℂ y' = diagonal d)
    (r : ∀ i, H.wt i ≠ 0 → d i ≠ 0) : w ∈ intermediateFieldAlgebraicClosure H ℂ {0} := fun z p i q => by
  obtain ⟨t, ht⟩ := σ.existsBaseDiagonalIdentity c
  have := congrFun (hm.colIdentity y z) i
  rw [e, a, mulVec_diagonal, show ad H.L ℂ y *ᵥ z = 0 from funext fun j => by
    rw [ht, ringHomEqSupport, mulVec_diagonal]
    exact mul_eq_zero.2 ((eq_or_ne (H.wt j) 0).imp (fun s => by simp [s, dotProduct]) (p j)), mulVec_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (r i q)
theorem subringInProof_56 (c : ℕ) (k : Type) [Field k] [CharZero k] : SubringLamCondition c (⊤ : Subring k) :=
  ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c.factorial_ne_zero)⟩
open Classical in
theorem existsSubringSubmodule (ssImpl : ChevalleyGroups.SSImpl) {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {x : MatrixMvPolynomialCondition n k} (s : SubringCoeffCondition (matrixInProof_158 H.L.c k x)) :
    ∃ r ∈ G H ⊤ (⊤ : Subring k), ∃ r' ∈ G H ⊤ (⊤ : Subring k), r * r' = 1 ∧ r *ᵥ x ∈ submoduleInProof_108 H k {0} ∧ ∃ t, ad H.L k (r *ᵥ x) = ringHomEqSupport H t ∧
      l ≤ (matrixInProof_158 H.L.c k x).charpoly.natTrailingDegree ∧ ((matrixInProof_158 H.L.c k x).charpoly.natTrailingDegree ≤ l →
        ∀ i, H.wt i ≠ 0 → (fun j => (H.wt i j : k)) ⬝ᵥ t ≠ 0) := by
  obtain ⟨c, -, hc⟩ := ssImpl n l H σ
  have γ := (existsIsUnitFactorial σ k).1
  obtain ⟨r, r1, r2⟩ := (hc ⊤ k (subringInProof_56 σ c k)).2.1 x s
  rw [valuationIdentityIdentity_5 γ.two] at r1
  obtain ⟨r', addBound, zMod_4, hboundaryEq⟩ := γ.mulEqOne r1
  obtain ⟨t, ht⟩ := σ.existsBaseDiagonalIdentity r2
  have q := charpolyEqUniv (A := matrixInProof_158 H.L.c k x) hboundaryEq (show ad H.L k x * r' = r' * ringHomEqSupport H t by
    rw [← ht, MvPolynomialIsHomogeneousCondition.singleIdentity_3 (γ.lieInProof_4 r1).2 zMod_4, ← mul_assoc, ← mul_assoc, hboundaryEq, one_mul])
  have u : (Finset.univ.filter fun i => H.wt i = 0) ⊆ Finset.univ.filter fun i => (fun j => (H.wt i j : k)) ⬝ᵥ t = 0 :=
    Finset.monotone_filter_right _ fun i _ p => by simp [p, dotProduct]
  rw [q]
  exact ⟨r, r1, r', addBound, zMod_4, r2, t, ht, σ.rank.ge.trans (Finset.card_le_card u), fun p i a b => a (Finset.mem_filter.1
    ((Finset.eq_of_subset_of_card_le u (p.trans σ.rank.ge)).ge (Finset.mem_filter.2 ⟨Finset.mem_univ i, b⟩))).2⟩
theorem sMemEval (ssImpl : ChevalleyGroups.SSImpl) (F : Subfield ℂ) (g : FlipCondition n F) (hg : g.map (algebraMap F ℂ) ∈ G H ⊤ (⊤ : Subring ℂ)) {P P' d} (e : P * P' = 1)
    (f : g.map (algebraMap F ℂ) * P = P * diagonal d) : ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧
      ∀ b ∈ G H ⊤ (⊤ : Subring ℂ), (∀ v, g.map (algebraMap F ℂ) *ᵥ v = v → b *ᵥ v = v) → ϱ⁻¹ * b * ϱ ∈ T H ⊤ := by
  classical
  obtain ⟨c, -, hc⟩ := ssImpl n l H σ
  obtain ⟨γ, -, μ⟩ := existsIsUnitFactorial σ ℂ
  obtain ⟨s, s1, t, t1, u, u1, s2, submoduleInProof_36⟩ := (hc ⊤ ℂ (subringInProof_56 σ c ℂ)).1 _ hg
  obtain ⟨s', s3Impl, -, s4Impl⟩ := γ.mulEqOne s1
  obtain ⟨y₁, d₁, y1Impl, y2, hRLeY, -⟩ := γ.idealMemAdjoin
  obtain ⟨w, -, rfl⟩ := Decompositions.coeffIff.1 t1
  have v1 := succPowSuccEq e f s4Impl s2 submoduleInProof_36 (isNilpotentInProof_6 (ρ := 1) (monotoneInProof_6 ((Decompositions.mvPolynomialIffSubmodule γ.toTwoFamGenSymData).1 u1).2 fun v p => p.2)) (v := y₁) (funext fun i => by
    rw [Decompositions.logBound_4, mulVec_diagonal]
    exact (eq_or_ne (H.wt i) 0).elim (fun p => by simp [p, Decompositions.oneIdentity_16]) fun p => by rw [y2 i p, mul_zero])
  obtain ⟨y, maxInProof, ofRealInv⟩ := charpolyIdentity (c := H.L.c) (g - 1) (v := s' *ᵥ y₁) (by rwa [subIdentity_43, matrixIff_8])
  rw [charpolyEqUniv (A := matrixInProof_158 H.L.c ℂ _) (d := d₁) s4Impl (y1Impl ▸ ((γ.lieInProof_4 s3Impl).2 y₁).symm :)] at ofRealInv
  replace ofRealInv := ofRealInv.trans ((Finset.card_le_card (Finset.monotone_filter_right _ fun i _ p => by_contra fun q =>
    (hRLeY i q).ne_zero p)).trans σ.rank.le)
  let k := algebraicClosure F ℂ
  have : IsAlgClosed k := (algebraicClosure.isAlgClosure F ℂ).isAlgClosed
  rw [← charpolyIdentity_3 (algebraMap F k), algebraMapIdentity_2] at ofRealInv
  obtain ⟨r, r1, r', r2, addBound, zMod_4, t, hboundaryEq, -, hideal⟩ := existsSubringSubmodule σ ssImpl ((linearIndependentAdjoin σ.isKillingDistinct).idealMemAdjoin fun x p =>
    let ⟨_, _, _, _, _, _, _, _, q, _⟩ := existsSubringSubmodule σ ssImpl p; ofRealInv.trans q)
  let ψ := algebraMap k ℂ
  have two := (existsIsUnitFactorial σ k).1.two
  replace r1 : r.map ψ ∈ _ := mapMatrixMemTop ψ two r1
  replace r2 : r'.map ψ ∈ _ := mapMatrixMemTop ψ two r2
  have al : ∀ i j, IsAlgebraic F (r'.map ψ i j) := fun i j => mem_algebraicClosure_iff.1 (r' i j).2
  replace addBound : r.map ψ * r'.map ψ = 1 := by rw [← Matrix.map_mul, addBound]; simp
  have z : ψ ∘ (r *ᵥ algebraMap F k ∘ y) = r.map ψ *ᵥ algebraMap F ℂ ∘ y := mapMatrixIdentity_7 ψ _ _
  replace zMod_4 : r.map ψ *ᵥ algebraMap F ℂ ∘ y ∈ submoduleInProof_108 H ℂ {0} := z ▸ fun i p => (congrArg ψ (zMod_4 i p)).trans ψ.map_zero
  let χ : (Fin l → ℤ) →+ ℂ := .mk' (fun v => ψ ((fun j => (v j : k)) ⬝ᵥ t)) fun a b => by
    simp only [Pi.add_apply, Int.cast_add, dotProduct, add_mul, Finset.sum_add_distrib, map_add]
  replace hboundaryEq : ad H.L ℂ (r.map ψ *ᵥ algebraMap F ℂ ∘ y) = diagonal fun i => χ (H.wt i) :=
    z ▸ (algebraMapIdentity_2 (c := H.L.c) ψ _).symm.trans ((congrArg (Matrix.map · ψ) hboundaryEq).trans (diagonal_map ψ.map_zero))
  replace hideal : ∀ i, H.wt i ≠ 0 → χ (H.wt i) ≠ 0 := fun i p => (map_ne_zero ψ).2 (hideal ofRealInv i p)
  replace maxInProof := (totalDegreeIffEval (algebraMap F ℂ)).2 maxInProof
  rw [subIdentity_43, matrixIff_8] at maxInProof
  have fractionRingSubring : ∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → τ.toRingHom ∘ algebraMap F ℂ ∘ y = algebraMap F ℂ ∘ y := fun τ p => funext fun i => p _
  clear z ofRealInv
  generalize algebraMap F ℂ ∘ y = Y, r.map ψ = R, r'.map ψ = ϱ at *
  have baseInProof_2 : ϱ *ᵥ R *ᵥ Y = Y := by rw [mulVec_mulVec, mul_eq_one_comm.1 addBound, one_mulVec]
  refine ⟨ϱ, r2, al, fun τ p => ?_, fun b p q => ?_⟩ <;> rw [inv_eq_left_inv addBound]
  · have m : R * ϱ.map τ.toRingHom ∈ _ := mul_mem r1 (mapMatrixMemTop τ.toRingHom γ.two r2)
    have m' : R.map τ.toRingHom * ϱ ∈ _ := mul_mem (mapMatrixMemTop τ.toRingHom γ.two r1) r2
    obtain ⟨ω, hω⟩ := γ.optionEquivLeftEqZero μ (γ.lieInProof_4 m).2 (g' := R.map τ.toRingHom * ϱ)
      (Decompositions.mulEqOne_6 addBound (by rw [← Matrix.map_mul, mul_eq_one_comm.1 addBound]; simp))
      (mvPolynomialIff σ (γ.lieInProof_4 m).2 (y := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, ← mapMatrixIdentity_7, baseInProof_2, fractionRingSubring τ p])
        (fun i q => (congrArg τ (zMod_4 i q)).trans τ.map_zero) hboundaryEq hideal)
      (mvPolynomialIff σ (γ.lieInProof_4 m').2 (y' := τ.toRingHom ∘ (R *ᵥ Y)) (by rw [← mulVec_mulVec, baseInProof_2, mapMatrixIdentity_7, fractionRingSubring τ p]) zMod_4
        ((algebraMapIdentity_2 (c := H.L.c) _ _).symm.trans ((congrArg (Matrix.map · τ.toRingHom) hboundaryEq).trans (diagonal_map τ.toRingHom.map_zero)))
        fun i q => (map_ne_zero τ.toRingHom).2 (hideal i q))
    exact ⟨m, fun j q => (hω.ex γ.toTwoFamGenSymData m j).imp fun i s => hω.scalarColumnImage q s.1⟩
  · have m := mul_mem (mul_mem r1 p) r2
    refine gMemTop_3 σ χ (fun i s m m0 => smul_ne_zero m0.ne' (hideal i s)) m fun a a' s => mul_left_cancel₀ s ?_
    have := congrFun₂ ((γ.lieInProof_4 m).2 (R *ᵥ Y)) a a'
    rw [← mulVec_mulVec, ← mulVec_mulVec, baseInProof_2, q Y maxInProof, hboundaryEq, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm
theorem mulMemTop_6 (ssImpl : ChevalleyGroups.SSImpl) (F : Subfield ℂ) {κ : Type} [Fintype κ] (j : Option κ → FlipCondition n ℂ)
    (m : ∀ a, j a ∈ G H ⊤ ⊤ ⊓ MonoidHom.mrange (algebraMap F ℂ).mapMatrix) (cm : ∀ a b, j a * j b = j b * j a) (s : ∀ a, SubringCoeffCondition (j a))
    {p : ℕ} (v : SubgroupZModCondition.MatrixSubmoduleArithmeticAction p) (hp : n + 1 < p) (finrankEqProd : ∀ a i i', v.ν (((j (some a) - 1) ^ n) i i') ≤ (p : ℝ)⁻¹) :
    ∃ ϱ ∈ G H ⊤ (⊤ : Subring ℂ), (∀ i j, IsAlgebraic F (ϱ i j)) ∧
      (∀ τ : ℂ ≃+* ℂ, (∀ a : F, τ a = a) → ϱ⁻¹ * ϱ.map τ ∈ N H ⊤ ⊤) ∧ ∀ a, ϱ⁻¹ * j a * ϱ ∈ T H ⊤ := by
  obtain ⟨P, P', d, u, f⟩ := mulEqDiagonal_4 j cm s
  obtain ⟨_, ⟨g1, g, rfl⟩, γ, g2, continuousLinearMapInProof⟩ := normLeBoundedContinuousFunction _ (m none) (f none) (fun a => j (some a)) (fun a => d (some a)) Finset.univ fun a _ =>
    ⟨m _, f _, fun i _ => xEqOne v.sumLeMul v.hp.1 v.hp.2 hp (tBound v.sumLeMul u (powEqDiagonal (mulEqDiagonal_6 (f _)) n) (finrankEqProd a) i)⟩
  obtain ⟨ϱ, r1, r2, addBound, zMod_4⟩ := sMemEval σ ssImpl F g g1 u g2
  refine ⟨ϱ, r1, r2, addBound, fun a => zMod_4 _ (m a).1 fun v t => matrixIff_8.1 (valueEqZero_204 u (mulEqDiagonal_6 g2) (mulEqDiagonal_6 (f a))
    (fun i s => sub_eq_zero.2 ?_) (matrixIff_8.2 t))⟩
  cases a
  exacts [(continuousLinearMapInProof i (sub_eq_zero.1 s)).1, (continuousLinearMapInProof i (sub_eq_zero.1 s)).2 _ (Finset.mem_univ _)]
omit σ
theorem metricStrictBound {p : ℕ} (e : Loc p) (w : IsNoetherianRingMaximalIdeal e.W e.ϖ) (a : e.K) (q : e.v.ν a < 1) : e.v.ν a ≤ (p : ℝ)⁻¹ := by
  obtain ⟨-, finsuppStrictBound, w1Impl⟩ := w
  have m : ∀ a : e.K, a ∈ e.W ↔ e.v.ν a ≤ 1 := fun a => e.valuationLePow_2 a
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (w1Impl.le ((IsLocalRing.mem_maximalIdeal ⟨a, (m a).2 q.le⟩).2 fun z => by
    obtain ⟨u, hu⟩ := z.exists_left_inv
    have : u.1.1 * a.1 = 1 := congrArg (fun x : e.W => x.1.1) hu
    have := congrArg e.v.ν this
    rw [map_mul, map_one] at this
    exact this.not_lt (mul_lt_one_of_nonneg_of_lt_one_right ((m _).1 u.2) (e.v.ν.nonneg _) q)))
  rw [← show u.1.1 * e.ϖ.1.1 = a.1 from congrArg (fun x : e.W => x.1.1) hu, map_mul, e.hϖ, ← e.v.hp.2]
  exact mul_le_of_le_one_left (e.v.ν.nonneg _) ((m _).1 u.2)
theorem tor (ssImpl : ChevalleyGroups.SSImpl) (elimBound : SubringCountableCondition) : TorsionPointsIsOfFinAddOrder := fun s => ⟨s.s.N + 1, Nat.succ_pos _, fun p e he hp b S hb constantCoeffEqAdd fb hS => by
  subst he
  have σ := e.hH.1
  obtain ⟨w1Impl, -, -, -, -, -, -, w2Impl⟩ := elimBound.2 p e
  have subInProof_6 : G e.H ⊤ e.W.toSubring ≤ G e.H ⊤ ⊤ :=
    sup_le (maxBound fun ν u _ _ => gMembership (submonoidSubsetClosureMem ν trivial trivial)) (monotoneLe fun i a b _ _ => leSupRightMvPolynomialMem a b trivial)
  let j : Option S → FlipCondition e.s.N e.K := fun a => a.elim b Subtype.val
  have hj : ∀ a, j a ∈ G e.H ⊤ ⊤ ∧ PadicFrobenius.SSImpl (j a) ∧ (j a).map e.σ = j a := by
    rintro (_ | ⟨a, m⟩)
    exacts [⟨hb, constantCoeffEqAdd, fb⟩, ⟨subInProof_6 (hS a m).1, (hS a m).2.1, (hS a m).2.2.1⟩]
  have cm : ∀ a a', j a * j a' = j a' * j a := by
    rintro (_ | ⟨a, m⟩) (_ | ⟨a', m'⟩)
    exacts [rfl, (hS a' m').2.2.2.1.symm, (hS a m).2.2.2.1, (hS a m).2.2.2.2.1 a' m']
  obtain ⟨ϱ, r1, r2, addBound, zMod_4⟩ := mulMemTop_6 σ ssImpl (e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) (fun a => (j a).map e.K.subtype)
    (fun a => ⟨mapMatrixMemTop e.K.subtype two_ne_zero.isUnit (hj a).1, of fun i i' => ⟨j a i i', (j a i i').2,
      (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ (hj a).2.2 i i'))⟩, Matrix.ext fun _ _ => rfl⟩)
    (fun a a' => by rw [← Matrix.map_mul, cm, Matrix.map_mul]) (fun a => endIsSemisimpleOfSquarefreeAevalEq_2 _ (hj a).2.1) e.v hp fun a i i' => by
      rw [← subIdentity_43, ← Matrix.map_pow]; exact metricStrictBound e w1Impl _ ((hS _ a.2).2.2.2.2.2 i i')
  refine ⟨ϱ, ⟨r1, r2, fun τ t => addBound τ fun a => sub_eq_zero.1 (e.v.ν.nonpos_iff.1 (le_of_forall_pos_le_add fun ε ε0 => ?_))⟩,
    ⟨fb, zMod_4 none⟩, fun a m => ⟨(hS a m).2.2.1, zMod_4 (some ⟨a, m⟩)⟩⟩
  obtain ⟨x, hx⟩ := (w2Impl ⟨a.1, a.2.1⟩).1 (Subtype.ext ((e.hK.1 _).trans a.2.2)) ε ε0
  rw [show τ a - a = τ (a - x) - (a - x) by simp, zero_add]
  exact (tailGt e.v.sumLeMul ε0.le).sub_mem ((t _).trans_le hx.le) hx.le⟩

end PureShimura.NumberFieldLamCondition
