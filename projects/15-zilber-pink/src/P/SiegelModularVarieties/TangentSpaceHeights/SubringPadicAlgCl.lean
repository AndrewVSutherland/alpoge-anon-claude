import P.SiegelModularVarieties.TangentSpaceHeights.LtOneIffLtOneFinitePlace
import P.SiegelModularVarieties.TangentSpaceHeights.FderivLeNonnegative

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.hPowIdentity_8
open Matrix SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof HsImpl submoduleInProof_10)

section
variable {m n : ℕ} {L : Type} [Field L] [CharZero L] {S : Fin m → ℂ} {X Z N : ℕ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L}

def subringPadicAlgCl (E : IntermediateField (submoduleMatrix_5 T) L) (ev : subringInProof_12 T →+* ℂ) (w : ValuationSubring ℂ) : Subring L where
  carrier := {f | ∃ α ∈ subringInProof_15 T, α ∈ E ∧ w.valuation (val ev α) = 1 ∧ α * f ∈ subringInProof_15 T}
  mul_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, k1Impl, k2Impl, k3, k4⟩
    refine ⟨α * β, mul_mem h1 k1Impl, mul_mem h2 k2Impl, ?_, ?_⟩
    · rw [IntegralClosureBounds.algebraMapInProof_2 _ (IntegralClosureBounds.aMembership_6 h1) (IntegralClosureBounds.aMembership_6 k1Impl), map_mul, h3, k3, one_mul]
    · rw [mul_mul_mul_comm]; exact mul_mem h4 k4
  add_mem' := by
    rintro a b ⟨α, h1, h2, h3, h4⟩ ⟨β, k1Impl, k2Impl, k3, k4⟩
    refine ⟨α * β, mul_mem h1 k1Impl, mul_mem h2 k2Impl, ?_, ?_⟩
    · rw [IntegralClosureBounds.algebraMapInProof_2 _ (IntegralClosureBounds.aMembership_6 h1) (IntegralClosureBounds.aMembership_6 k1Impl), map_mul, h3, k3, one_mul]
    · have : α * β * (a + b) = β * (α * a) + α * (β * b) := by ring
      rw [this]; exact add_mem (mul_mem k1Impl h4) (mul_mem h1 k4)
  one_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using one_mem (subringInProof_15 T)⟩
  zero_mem' := ⟨1, one_mem _, one_mem _, by simp, by simpa using zero_mem (subringInProof_15 T)⟩
  neg_mem' := by
    rintro a ⟨α, h1, h2, h3, h4⟩
    exact ⟨α, h1, h2, h3, by rw [mul_neg]; exact neg_mem h4⟩
variable {E : IntermediateField (submoduleMatrix_5 T) L} {ev : subringInProof_12 T →+* ℂ} {w : ValuationSubring ℂ}

lemma fMembership_22 {k : ℕ} (hk : w.valuation (k : ℂ) = 1) {f : L} (h : k * f ∈ subringInProof_15 T) : f ∈ subringPadicAlgCl E ev w :=
  ⟨k, natCast_mem _ k, natCast_mem _ k, by rwa [IntegralClosureBounds.padicValNatIdentity], h⟩
lemma fMembership_43 {f : L} (h : f ∈ subringInProof_15 T) : f ∈ subringPadicAlgCl E ev w := fMembership_22 (k := 1) (by simp) (by simpa using h)
lemma toSubringBound {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : SubringValuationCondition T E ev w O) : subringPadicAlgCl E ev w ≤ O.toSubring := by
  rintro f ⟨α, h1, h2, h3, h4⟩
  have a1 : O.valuation α = 1 := le_antisymm ((O.valuation_le_one_iff _).2 (IntegralClosureBounds.aMemO.1 h1 O hT))
    (not_lt.1 fun c => (h α h1 h2 c).ne h3)
  have := (O.valuation_le_one_iff _).2 (IntegralClosureBounds.aMemO.1 h4 O hT)
  rw [map_mul, a1, one_mul] at this
  exact (O.valuation_le_one_iff _).1 this
lemma valuationBound_67 (h : ModelInProof S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) {f a b : L} (hf : f ∈ subringPadicAlgCl E ev w) (ha : a ∈ subringInProof_12 T)
    (hb : b ∈ subringInProof_12 T) (e : f * b = a) : w.valuation (val ev a) ≤ w.valuation (val ev b) := by
  obtain ⟨α, h1, -, h3, h4⟩ := hf
  have : val ev (α * a) = val ev (α * f * b) := by rw [mul_assoc, e]
  rw [IntegralClosureBounds.algebraMapInProof_2 _ (IntegralClosureBounds.aMembership_6 h1) ha, IntegralClosureBounds.algebraMapInProof_2 _ (IntegralClosureBounds.aMembership_6 h4) hb] at this
  have t := congrArg w.valuation this
  rw [map_mul, map_mul, h3, one_mul] at t
  rw [t]; exact mul_le_of_le_one_left' (evalMemCard h w hw h4)
lemma valuationLtOne_70 {O : ValuationSubring L} (hT : ∀ i, T i ∈ O) (h : SubringValuationCondition T E ev w O) {f : L} (hf : f ∈ subringPadicAlgCl E ev w)
    (hE : f ∈ E) (hq : f ∈ subringInProof_12 T) (h0 : O.valuation f < 1) : w.valuation (val ev f) < 1 := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  have := h _ h4 (mul_mem h2 hE) (by
    rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (IntegralClosureBounds.aMemO.1 h1 O hT))).trans_lt h0)
  rwa [IntegralClosureBounds.algebraMapInProof_2 _ (IntegralClosureBounds.aMembership_6 h1) hq, map_mul, h3, one_mul] at this
lemma isLocalRingToSubring (h : ModelInProof S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) : IsLocalRing ↥(subringPadicAlgCl E ev w ⊓ E.toSubring) := by
  have k : ∀ (f : ↥(subringPadicAlgCl E ev w ⊓ E.toSubring)) α, α ∈ subringInProof_15 T → α ∈ E → α * f ∈ subringInProof_15 T →
      w.valuation (val ev (α * f)) = 1 → IsUnit f := fun f α h1 h2 h4 e => by
    have pairIdentity : (f : L) ≠ 0 := fun c => by simp [c] at e
    exact IsUnit.of_mul_eq_one ⟨(f : L)⁻¹, ⟨α * f, h4, mul_mem h2 f.2.2, e, by rwa [mul_inv_cancel_right₀ pairIdentity]⟩,
      E.inv_mem f.2.2⟩ (Subtype.ext (mul_inv_cancel₀ pairIdentity))
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  obtain ⟨α, h1, h2, h3, h4⟩ := f.2.1
  rcases (evalMemCard h w hw h4).eq_or_lt with e | e
  · exact .inl (k f α h1 h2 h4 e)
  · have : α * ((1 - f : ↥(subringPadicAlgCl E ev w ⊓ E.toSubring)) : L) = α - α * f := by push_cast; ring
    refine .inr (k _ α h1 h2 (this ▸ sub_mem h1 h4) ?_)
    rw [this, IntegralClosureBounds.valuationBound_11 _ (IntegralClosureBounds.aMembership_6 h1) (IntegralClosureBounds.aMembership_6 h4), Valuation.map_sub_eq_of_lt_left _ (h3 ▸ e), h3]
lemma commutesIntermediateFieldEq (σ : L ≃ₐ[submoduleMatrix_5 T] L) (i : Fin (n + 1)) : σ (T i) = T i :=
  σ.commutes ⟨T i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
lemma subsetAdjoinAddMemMem {O : ValuationSubring L} (hO : IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O) (i : Fin (n + 1)) : T i ∈ O := by
  simpa using (hO (MvPolynomial.X i)).1
lemma sysMem {O : ValuationSubring L} (hO : IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O) (σ : L ≃ₐ[submoduleMatrix_5 T] L)
    (i : Fin (n + 1)) : T i ∈ natDegreeNeEval_2 O σ := by
  change σ (T i) ∈ O
  rw [commutesIntermediateFieldEq]; exact subsetAdjoinAddMemMem hO i

variable [IsAlgClosed L] [FiniteDimensional (submoduleMatrix_5 T) E] {O : ValuationSubring L}
lemma algebraMapMemJ (H : IntegralClosureBounds.CharZeroIsAlgClosedCondition_15) (h : ModelInProof S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O)
    {f : L} (hE : f ∈ E) {k : ℕ} (hf : T 0 ^ k * f ∈ subringPadicAlgCl E ev w)
    (ht : ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, SubringValuationCondition T E ev w (natDegreeNeEval_2 O σ) → σ f ∈ O) : f ∈ subringPadicAlgCl E ev w := by
  obtain ⟨α, h1, h2, h3, h4⟩ := hf
  let φ : subringInProof_15 T →+* w := (ev.comp (Subring.inclusion fun _ => IntegralClosureBounds.aMembership_6)).codRestrict w fun x => by
    have := evalMemCard h w hw x.2
    rw [IntegralClosureBounds.valInProof _ (IntegralClosureBounds.aMembership_6 x.2)] at this
    exact (w.valuation_le_one_iff _).1 this
  have hm : ∀ (a : L) (ha : a ∈ subringInProof_15 T), (⟨a, ha⟩ : subringInProof_15 T) ∈ (IsLocalRing.maximalIdeal w).comap φ ↔
      w.valuation (val ev a) < 1 := fun a ha => by
    rw [IntegralClosureBounds.valInProof _ (IntegralClosureBounds.aMembership_6 ha)]; exact w.valuation_lt_one_iff (φ ⟨a, ha⟩)
  have alg : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := h.basis.isAlgebraic_field
  have : IsAlgClosure (submoduleMatrix_5 T) L := ⟨inferInstance, alg⟩
  obtain ⟨β, k1Impl, k2Impl, k3⟩ := H n L T h.basis O E ((IsLocalRing.maximalIdeal w).comap φ) ⟨α * f, mul_mem h2 hE⟩ k
    inferInstance hO (by rw [mul_left_comm]; exact h4) fun ι hι => by
      let σ : L ≃ₐ[submoduleMatrix_5 T] L := AlgEquiv.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _)
      have e : ∀ b : E, σ b = ι b := fun b => ι.liftNormal_commutes L b
      have polynomialMvPolynomial : SubringValuationCondition T E ev w (natDegreeNeEval_2 O σ) := fun a ha aE c =>
        (hm a ha).1 (hι ⟨a, aE⟩ ha (e ⟨a, aE⟩ ▸ (comapIffValuation_6 O _ a).1 c))
      rw [← e]
      change σ (α * f) ∈ O
      rw [map_mul]
      exact mul_mem (IntegralClosureBounds.aMemO.1 h1 _ (sysMem hO σ) : α ∈ natDegreeNeEval_2 O σ) (ht σ polynomialMvPolynomial)
  refine ⟨β * α, mul_mem k1Impl h1, mul_mem β.2 h2, ?_, by rw [mul_assoc]; exact k3⟩
  rw [IntegralClosureBounds.algebraMapInProof_2 _ (IntegralClosureBounds.aMembership_6 k1Impl) (IntegralClosureBounds.aMembership_6 h1), map_mul, h3, mul_one]
  exact le_antisymm (evalMemCard h w hw k1Impl) (not_lt.1 fun c => k2Impl ((hm _ k1Impl).2 c))
lemma evalLePow_2 (H : IntegralClosureBounds.CharZeroIsAlgClosedCondition_15) (h : ModelInProof S X Z T ξ ev N) (hw : ∀ i, S i ∈ w) (hO : IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) O)
    {z q : L} (hz : z ∈ subringPadicAlgCl E ev w) (hq : q ∈ subringPadicAlgCl E ev w) (e : T 0 = z * q) {f : L} (hE : f ∈ E) {k : ℕ}
    (hf : z ^ k * f ∈ subringPadicAlgCl E ev w)
    (ht : ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, O.valuation (σ z) < 1 → SubringValuationCondition T E ev w (natDegreeNeEval_2 O σ) → σ f ∈ O) : f ∈ subringPadicAlgCl E ev w := by
  refine algebraMapMemJ H h hw hO hE (k := k) ?_ fun σ polynomialMvPolynomial => ?_
  · rw [e, mul_pow, mul_right_comm]; exact mul_mem hf (pow_mem hq k)
  · have le := toSubringBound (sysMem hO σ) polynomialMvPolynomial
    rcases ((O.valuation_le_one_iff (σ z)).2 (le hz)).eq_or_lt with c | c
    · have := (O.valuation_le_one_iff (σ (z ^ k * f))).2 (le hf)
      rwa [map_mul, map_pow, map_mul, map_pow, c, one_pow, one_mul, O.valuation_le_one_iff] at this
    · exact ht σ c polynomialMvPolynomial
end

theorem fMembershipLeftNeZeroOfMul (H : IntegralClosureBounds.CharZeroIsAlgClosedCondition_15) : SubalgebraIsTranscendenceBasis := by
  intro m n L _ _ _ S X Z T ξ ev N i₀ Q E _ O w ψ M h e hEMembership_4 hEqInProof_60 sysInProof_3 hO hN hw ht
  have x : ∀ i, ξ i ∈ subringPadicAlgCl E ev w := fun i => fMembership_22 hN (h.hs i).1
  have q := IntegralClosureBounds.aevalMemAdjoin _ x Q
  have z0 : ξ i₀ ≠ 0 := left_ne_zero_of_mul (e ▸ h.basis.1.ne_zero 0)
  have aevalIdentity_14 := pow_ne_zero M z0
  have := evalLePow_2 H h hw hO (x i₀) q e (div_mem hEqInProof_60 (pow_mem hEMembership_4 M)) (k := M)
    (by rw [mul_div_cancel₀ _ aevalIdentity_14]; exact fMembership_43 sysInProof_3) fun σ c polynomialMvPolynomial => by
      rw [← O.valuation_le_one_iff, map_div₀, map_pow, map_div₀, map_pow,
        div_le_one₀ (pow_pos (by simpa [zero_lt_iff] using z0) M)]
      refine (ht σ c polynomialMvPolynomial).trans (pow_le_pow_left₀ zero_le' ?_ M)
      rw [← commutesIntermediateFieldEq σ 0, e, map_mul, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (toSubringBound (sysMem hO σ) polynomialMvPolynomial q))
  have r := valuationBound_67 h hw this (IntegralClosureBounds.aMembership_6 sysInProof_3) (pow_mem (aMembershipPosMem h i₀) M) (div_mul_cancel₀ _ aevalIdentity_14)
  rwa [IntegralClosureBounds.valuationEqUnder _ (aMembershipPosMem h i₀), h.optionEquivLeftEqAeval, map_pow] at r

theorem existsIntermediateFieldSubmodule (hsuImpl : CharZeroIsAlgClosedCondition_23) (deg : BinaryPolynomialIsAlgClosedCondition) (H : IntegralClosureBounds.CharZeroIsAlgClosedCondition_15) (sys : MatrixSubmoduleCondition_2) : SubringCharZeroCondition_8 := by
  intro g M m n hM L _ _ _ I c₀ t τ τ' S X Z T ξ ev N l G v v' w O D hl ho ok gt z0 hN hw mm hO hz polynomialMvPolynomial ex
  have M0 : 0 < M := hM.2.1.choose_spec.1.1
  have h := D.mod
  obtain ⟨_, hs⟩ := hsuImpl g M m n hM.1 M0
  obtain ⟨hζ, hU, -⟩ := hs L I c₀ S X Z T ξ ev N l G h D.two ho ok
  obtain ⟨_, hd⟩ := deg g M m n hM
  have fd := (hd L I c₀ S X Z T ξ ev N l G h D.two hl.pos ok).1
  obtain ⟨v2, nIdentity_3⟩ := powEqOne_3 w.valuation (by simpa using valuationEqOne_19 w.valuation 2) (valuationEqOne_19 w.valuation N) hN
  have matrixVandermondeEq : w.valuation ((2 ^ g * N : ℕ) : ℂ) = 1 := by push_cast; rw [map_mul, map_pow, v2, nIdentity_3]; simp
  have g0Impl : 2 ^ g * N ≠ 0 := by have := h.pos; positivity
  have x : ∀ i, ξ i ∈ subringPadicAlgCl (G.K T ξ) ev w := fun i => fMembership_22 nIdentity_3 (h.hs i).1
  have u1 : ∀ a, G.U a ∈ subringPadicAlgCl (G.K T ξ) ev w := fun a => fMembership_22 matrixVandermondeEq (by push_cast; exact (hU a).1)
  have primrecGtUnpair : ∀ a, G.U' a ∈ subringPadicAlgCl (G.K T ξ) ev w := fun a => fMembership_22 matrixVandermondeEq (by push_cast; exact (hU a).2)
  have q1Impl : ∀ a, G.U a ∈ subringInProof_12 T := fun a => aMembership_5 g0Impl (by push_cast; exact (hU a).1)
  have q2Impl : ∀ a, G.U' a ∈ subringInProof_12 T := fun a => aMembership_5 g0Impl (by push_cast; exact (hU a).2)
  have algebraMapInl_3 : ∀ i, ξ i ∈ G.K T ξ := fun i => IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨i, rfl⟩)))
  have e1 : ∀ a, G.U a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨a, rfl⟩))
  have e2 : ∀ a, G.U' a ∈ G.K T ξ := fun a => IntermediateField.subset_adjoin _ _ (.inr ⟨a, rfl⟩)
  have totalDegreeGt := aMembershipPosMem h
  rcases t with ⟨T', c₁⟩ | ⟨Z', a', c₁⟩
  · obtain ⟨γ, pm, k, hk⟩ := ex rfl
    refine ⟨γ, pm, ⟨k, hk⟩, mm γ pm ⟨k, fun y => ?_⟩⟩
    have := valuationLtOne_70 (subsetAdjoinAddMemMem hO) polynomialMvPolynomial (sub_mem (u1 y) (mul_mem (pow_mem (x _) k) (primrecGtUnpair _)))
      (sub_mem (e1 y) (mul_mem (pow_mem (algebraMapInl_3 _) k) (e2 _))) (sub_mem (q1Impl y) (mul_mem (pow_mem (totalDegreeGt _) k) (q2Impl _))) (hk y)
    rwa [IntegralClosureBounds.valuationBound_11 _ (q1Impl y) (mul_mem (pow_mem (totalDegreeGt _) k) (q2Impl _)), IntegralClosureBounds.algebraMapInProof_2 _ (pow_mem (totalDegreeGt _) k) (q2Impl _),
      IntegralClosureBounds.valuationEqUnder _ (totalDegreeGt _), h.optionEquivLeftEqAeval, (gt.2 _).1, (gt.2 _).2] at this
  · obtain ⟨N', s, hs, nlImpl, hq⟩ := mm
    refine ⟨N', s, hs, nlImpl, fun a => ?_⟩
    obtain ⟨-, a0, -, -, -, hZImpl, hρ, -⟩ := D.ty
    obtain ⟨Q, -, eQImpl⟩ := D.div
    obtain ⟨hτ, -, n0, -, -, rat⟩ := ok.loc
    obtain ⟨S0, inlInr_2⟩ := matrixSubgroup sys hl.ne_zero hτ n0
    have S1 : EvenAevalIdentityValuationData (2 * l) G.ζ G.U := evenMapMul G.j G.j.injective (by
      simpa only [ok.root, fun a => (ok.sys a).1] using S0)
    have submoduleMatrix : subgroupInProof_19 (2 * l) G.U := fun a => (inlInr_2 a).imp fun m hm c => hm (by rw [← (ok.sys _).1, c, map_zero])
    have lowOnePoint : ξ I.z ≠ 0 := fun c => z0 (by rw [← h.optionEquivLeftEqAeval, c, IntegralClosureBounds.valueEqZero_2])
    have := isLocalRingToSubring (E := G.K T ξ) h hw
    let ι := {φ : G.K T ξ →ₐ[submoduleMatrix_5 T] L // ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, finrankBound (G.K T ξ) σ = φ ∧ O.valuation (σ (ξ I.z)) < 1 ∧
      SubringValuationCondition T (G.K T ξ) ev w (natDegreeNeEval_2 O σ)}
    choose σ s1 s2 s3Impl using fun i : ι => i.2
    have : Nonempty ι := ⟨⟨_, 1, rfl, hz, polynomialMvPolynomial⟩⟩
    obtain ⟨η, D', k, D0Impl, f, f1, f2, pairIdentity, efImpl⟩ := fderivLeNonnegative S1 submoduleMatrix (by exact_mod_cast ho)
      (subringPadicAlgCl (G.K T ξ) ev w ⊓ (G.K T ξ).toSubring) two_ne_zero
      ⟨fMembership_22 (k := 2) (by simpa using v2) (by simpa using one_mem (subringInProof_15 T)), (G.K T ξ).inv_mem (ofNat_mem _ 2)⟩
      lowOnePoint a0 (fun a => ⟨u1 a, e1 a⟩) (fun V hV c hc => by
        obtain ⟨c', e, he⟩ := matrixIdentity_522 sys (dvd_trans (by norm_num) hM.1) M0 hl.ne_zero c
        have eq : G.U ((l : ℤ) • c) = G.ζ e * ξ (I.u c') := G.j.injective (by
          rw [map_mul, ok.root, (ok.sys _).1, he _ hτ _ n0, ← (rat c').1])
        have nz : c' ∉ Z' := fun m => hc (by rw [eq, hZImpl c' m, mul_zero])
        refine ⟨a' c', ?_⟩
        rw [eq, map_mul, oneIdentity_31 _ S1 (by have := hl.pos; omega), one_mul, ← map_pow, (hρ c' nz).1, map_mul, map_pow,
          valuationEqOne_27 V (hV ⟨x _, algebraMapInl_3 _⟩) (hV ⟨x _, algebraMapInl_3 _⟩) (hρ c' nz).2, mul_one, zpow_natCast])
      (fun i : ι => natDegreeNeEval_2 O (σ i)) (fun i => le_trans inf_le_left (toSubringBound (sysMem hO _) (s3Impl i)))
      (fun i => (comapIffValuation_6 O _ _).2 (s2 i)) (fun f k hf hi => by
        have submoduleZMod : f ∈ G.K T ξ := by
          have := (G.K T ξ).div_mem hf.2 (pow_mem (algebraMapInl_3 I.z) k)
          rwa [mul_div_cancel_left₀ _ (pow_ne_zero k lowOnePoint)] at this
        refine ⟨evalLePow_2 H h hw hO (x _) (IntegralClosureBounds.aevalMemAdjoin _ x Q) eQImpl submoduleZMod hf.1 fun ρ c t => ?_, submoduleZMod⟩
        have e : σ ⟨_, ρ, rfl, c, t⟩ f = ρ f := DFunLike.congr_fun (s1 ⟨_, ρ, rfl, c, t⟩) ⟨f, submoduleZMod⟩
        rw [← e]; exact hi _) ((4 : ℤ) • a)
    have le := toSubringBound (subsetAdjoinAddMemMem hO) polynomialMvPolynomial
    refine ⟨η, D', k, ⟨D0Impl, ?_⟩, hq a η D' k ⟨D0Impl, ?_⟩⟩
    · rw [← map_pow, ← efImpl, map_mul, map_pow, valuationEqOne_27 O (le f1.1) (le f2.1) (mul_inv_cancel₀ pairIdentity), one_mul]
    · have b1Impl := valuationBound_67 h hw f1.1 (pow_mem (q1Impl _) D') (pow_mem (totalDegreeGt _) k) efImpl
      have b2Impl := valuationBound_67 h hw f2.1 (pow_mem (totalDegreeGt I.z) k) (pow_mem (q1Impl ((4 : ℤ) • a + (2 * l : ℤ) • η)) D')
        (by rw [← efImpl, inv_mul_cancel_left₀ pairIdentity])
      have := le_antisymm b1Impl b2Impl
      rwa [IntegralClosureBounds.valuationEqUnder _ (q1Impl _), IntegralClosureBounds.valuationEqUnder _ (totalDegreeGt _), h.optionEquivLeftEqAeval, (gt.2 _).1, map_pow, map_pow] at this

end SiegelModularVarieties.hPowIdentity_8
