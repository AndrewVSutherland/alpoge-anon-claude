import P.FunctionFieldValuations.ProperModelCharts.SubmoduleRatFunc
import P.FunctionFieldValuations.ProperModelCharts.DescendProjectiveData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.BivariateMapAddLtTheory
open AlgebraicFunctionFields.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [submoduleInProof_4 K L] {m : ℕ}
  {Q : Fin m → valuationSubringInProof K L} {R : Subring K} {c : EtaleCoordinates K L m}

omit [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] in
theorem genLeDetLog {S : Subring L} (hc : ∀ a ∈ R, algebraMap K L a ∈ S) (hφ : c.φ ∈ S) (hz : c.z ∈ S)
    (hh : (c.val c.h)⁻¹ ∈ S) : c.ring R ≤ S := genBound.2 ⟨hc, by rintro _ (rfl | rfl | rfl) <;> assumption⟩

omit [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] in
theorem genMembershipMem : c.φ ∈ c.ring R ∧ c.z ∈ c.ring R ∧ (c.val c.h)⁻¹ ∈ c.ring R :=
  ⟨genMembership (by simp), genMembership (by simp), genMembership (by simp)⟩

theorem coeffEqPow_15 (h : ValuationSubringSubringCondition) (g : c.ValuationCondition R Q) {y : L} (hy : y ∈ c.ring R) :
    ∃ (n : ℕ) (p : K[X][Y]), (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = c.val c.h ^ n * y := by
  obtain ⟨-, -, h₁, h₂, -⟩ := h K L m Q R c g
  obtain ⟨n, hn⟩ := (h₂ y).1 hy
  obtain ⟨p, -, hp⟩ := (h₁ _).1 hn
  exact ⟨n, p, hp⟩

omit [CharZero K] in
theorem valuationEqIdeal (A : Subring L) (hc : ∀ a, algebraMap K L a ∈ A) (I : Ideal A) (h0 : I ≠ ⊥) (h1 : I ≠ ⊤) :
    ∃ P : valuationSubringInProof K L, (∀ f ∈ A, P.1 f ≤ 1) ∧ ∀ f ∈ I, P.1 (f : L) < 1 :=
  oneStrictBound_15 ⟨A.toSubsemiring, hc⟩ I h0 h1

theorem isSmooth (h : AckGtProjectiveData) (g : c.ValuationCondition ⊤ Q) (le : subringInProof_23 (⊤ : Subring K) c.φ ≤ c.ring ⊤) :
    c.IsSmoothInProof ⊤ := by
  by_contra n
  have hc : ∀ a, algebraMap K L a ∈ c.ring ⊤ := fun a => algebraMapMemGen trivial
  have mem : ∀ p, c.val p ∈ c.ring ⊤ := fun p =>
    aevalAevalMemGen (R := ⊤) (fun a _ => hc a) genMembershipMem.1 genMembershipMem.2.1 fun _ _ => trivial
  obtain ⟨h₁, h₂, -⟩ := h.univErase_3 K L m Q ⊤ c g
  obtain ⟨P, hP, hI⟩ := valuationEqIdeal (c.ring ⊤) hc (Ideal.span {⟨_, mem (diagonalEqSubmoduleZMod c.G)⟩, ⟨_, mem (derivative c.G)⟩})
    (fun e => h₂ (congrArg Subtype.val (Ideal.span_eq_bot.1 e ⟨_, mem (derivative c.G)⟩ (by simp)))) fun e => by
      obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 e)
      exact n ⟨a, a.2, b, b.2, congrArg Subtype.val e⟩
  have hφ := hP _ genMembershipMem.1
  refine algebraMapSubEqZero_2 P hφ (hP _ genMembershipMem.2.1) g.tr h₁ (fun y hy => ?_)
    (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp))) (hI ⟨_, mem _⟩ (Ideal.subset_span (by simp)))
  obtain ⟨w, e, hw⟩ := finitePlaceEqAlgebraMap g.tr P hφ hy
  have cl := (h.closure K L ⊤ (fun _ => trivial) c.φ g.tr).2.2.2.1
  obtain ⟨n, q, -, hq⟩ := coeffEqPow_15 h.univErase_3 g (le ((cl w).2 fun P l => (hw P l).1))
  obtain ⟨n', p, -, hp⟩ := coeffEqPow_15 h.univErase_3 g (le ((cl _).2 fun P l => (hw P l).2))
  have u : P.1 (c.val c.h) = 1 := le_antisymm (hP _ (mem _)) (by
    have := hP _ genMembershipMem.2.2
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 g.ne)] at this)
  unfold EtaleCoordinates.val at *
  exact ⟨c.h ^ n * p, c.h ^ n' * q, by simp only [map_mul, map_pow, hq, u, e, one_pow, mul_one],
    by simp only [map_mul, map_pow, hq, hp]; ring⟩

variable {W : ValuationSubring K} (V : OrderEmbOfFinCondition L W)

omit [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] in
def residueSubtype {S : Subring L} (h : S ≤ V.V.toSubring) : S →+* V.AlgebraicClosureMvPolynomialCarrier :=
  (residue V.V).comp (S.subtype.codRestrict V.V fun a => h a.2)

omit [IsAlgClosed K] [CharZero K] [submoduleInProof_4 K L] in
theorem residueSubtypeEqPolynomialIdentity {S : Subring L} (h : S ≤ V.V.toSubring) (a : S) : residueSubtype V h a = V.polynomialIdentity a :=
  (V.polynomialIdentityEqResidue_3 (h a.2)).symm

theorem valuationIff_15 {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : x ∈ U) :
    U.valuation x = 1 ↔ ¬ U.valuation x < 1 := by rw [not_lt, ((U.valuation_le_one_iff x).2 h).ge_iff_eq]

theorem uMembership_15 {F : Type} [Field F] (U : ValuationSubring F) {x : F} (h : U.valuation x = 1) : x⁻¹ ∈ U :=
  (U.valuation_le_one_iff _).1 (by simp [h])

theorem subEqSubmoduleSystem (h : AckGtProjectiveData) (hW : ∀ q : ℚ, (q : K) ∈ W) {φ : L} (hV : V ∈ isReducedCompleteOrthogonal W φ)
    (cs : Finset (EtaleCoordinates K L m)) (hc : ∀ c ∈ cs, c.φ = φ ∧ c.ValuationCondition W.toSubring Q ∧ c.z ∈ subringInProof_23 W.toSubring φ ∧
      subringInProof_23 W.toSubring φ ≤ c.ring W.toSubring ∧ c.IsSmoothInProof W.toSubring) (β : EtaleCoordinates K L m → L)
    (hβ : ∀ c, β c ∈ subringInProof_23 W.toSubring φ) (sum : ∑ c ∈ cs, β c * c.val c.h = 1) {y : V.AlgebraicClosureMvPolynomialCarrier}
    (hy : y ∈ subringInProof_23 (⊤ : Subring (ResidueField W)) (V.polynomialIdentity φ)) : ∃ y' ∈ subringInProof_23 W.toSubring φ, V.polynomialIdentity y' = y := by
  obtain ⟨_, _, hb, hb', -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, tr⟩ := hb V
  have le : subringInProof_23 W.toSubring φ ≤ V.V.toSubring := subringLeToSubring (fun a ha => (V.above a).2 ha) hV.1
  set A := (residueSubtype V le).range
  have iterateAttributeLe : ∀ a, a ∈ A ↔ ∃ y' ∈ subringInProof_23 W.toSubring φ, V.polynomialIdentity y' = a := fun a =>
    ⟨fun ⟨b, e⟩ => ⟨b, b.2, by rw [← e, residueSubtypeEqPolynomialIdentity]⟩, fun ⟨b, m, e⟩ => ⟨⟨b, m⟩, by rw [← e, residueSubtypeEqPolynomialIdentity]⟩⟩
  have submoduleValuationSubring : ∀ {a}, a ∈ subringInProof_23 W.toSubring φ → V.polynomialIdentity a ∈ A := fun m => (iterateAttributeLe _).2 ⟨_, m, rfl⟩
  have cBImpl : ∀ a ∈ W.toSubring, algebraMap K L a ∈ subringInProof_23 W.toSubring φ := fun a m => genLeSubring (algebraMapMemGen m)
  have subtypeCodRestrict_2 : φ ∈ subringInProof_23 W.toSubring φ := genLeSubring (genMembership rfl)
  have isAdicCompleteIdeal_2 : ∀ a, algebraMap (ResidueField W) V.AlgebraicClosureMvPolynomialCarrier a ∈ A := fun a => by
    obtain ⟨a, rfl⟩ := residue_surjective a
    exact V.polynomialIdentityEqAlgebraMap a ▸ submoduleValuationSubring (cBImpl a a.2)
  obtain ⟨y, hyV, rfl⟩ := V.yIdentity_7 y
  obtain ⟨s, hs, s1, hsy⟩ := (h.closure K L W hW φ (tr φ hV).1).2.2.2.2.2.2.2.1 V hV y hyV
  have s0 := V.polynomialIdentityIffValuation_2.2 s1
  rw [← iterateAttributeLe]
  by_contra n
  let I : Ideal A :=
    { carrier := {a | a.1 * V.polynomialIdentity y ∈ A}
      add_mem' := fun a b => by simpa [add_mul] using add_mem a b
      zero_mem' := by simp
      smul_mem' := fun a b e => by simpa [mul_assoc] using mul_mem a.2 e }
  obtain ⟨P, hP, hI⟩ := valuationEqIdeal A isAdicCompleteIdeal_2 I (fun e => by
    have : (⟨_, submoduleValuationSubring hs⟩ : A) ∈ I := show V.polynomialIdentity s * V.polynomialIdentity y ∈ A from V.polynomialIdentityIdentity (le hs) hyV ▸ submoduleValuationSubring hsy
    rw [e] at this
    exact s0 (congrArg Subtype.val this)) fun e => n (by
      have : (1 : A).1 * V.polynomialIdentity y ∈ A := (Ideal.eq_top_iff_one _).1 e
      simpa using this)
  obtain ⟨differentiableOnIdentity, hU⟩ := hb' ⟨V, P⟩
  set U := AnalyticOnNhdSubfieldCondition.ring ⟨V, P⟩
  have hUBound : subringInProof_23 W.toSubring φ ≤ U.toSubring := fun a m => (hU a).2.1.2 ⟨le m, hP _ (submoduleValuationSubring m)⟩
  have lt : ∀ a ∈ U, ∀ b, U.valuation b < 1 → U.valuation (a * b) < 1 := fun a m b l => by
    rw [map_mul]; exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff a).2 m)).trans_lt l
  have one : ∀ a ∈ subringInProof_23 W.toSubring φ, ¬ U.valuation a < 1 → P.1 (V.polynomialIdentity a) = 1 := fun a m l =>
    (hP _ (submoduleValuationSubring m)).eq_of_not_lt fun e => l ((hU a).2.2.2 ⟨le m, e⟩)
  obtain ⟨c, m, hh⟩ : ∃ c ∈ cs, ¬ U.valuation (c.val c.h) < 1 := by
    by_contra! e
    have := U.valuation.map_sum_lt one_ne_zero fun c m => lt _ (hUBound (hβ c)) _ (e c m)
    simp [sum] at this
  obtain ⟨rfl, g, onePoint_3, lc, a, ha, b, hb, smImpl⟩ := hc c m
  have hB : c.val c.h ∈ subringInProof_23 W.toSubring c.φ := aevalAevalMemGen cBImpl subtypeCodRestrict_2 onePoint_3 fun i j => (g.coeff i j).2
  have cUImpl : c.ring W.toSubring ≤ U.toSubring := genLeDetLog (fun a m => hUBound (cBImpl a m)) (hUBound subtypeCodRestrict_2) (hUBound onePoint_3)
    (uMembership_15 U ((valuationIff_15 U (hUBound hB)).2 hh))
  obtain ⟨G, hG⟩ := mapRingHomEqG_2 c.G fun i j => (g.coeff i j).1
  have zMod_7 := fun p => (aevalAevalIdentity_6 V (le subtypeCodRestrict_2) (le onePoint_3) p).2
  have powBoundInProof_77 : ∀ p : W[X][Y], c.val (p.map (mapRingHom W.subtype)) ∈ subringInProof_23 W.toSubring c.φ := fun p =>
    aevalAevalMemGen cBImpl subtypeCodRestrict_2 onePoint_3 fun i j => by simp
  have t' := (mv _).1 hV
  have : V.polynomialIdentity (s * y) / V.polynomialIdentity s ∈ submoduleRatFunc_2 A P := by
    refine smoothDetLog P A hP isAdicCompleteIdeal_2 (submoduleValuationSubring subtypeCodRestrict_2) (submoduleValuationSubring onePoint_3) t' (G := G.map (mapRingHom (residue W))) ?_ ?_ ?_ (submoduleValuationSubring hsy) (submoduleValuationSubring hs) ?_
    · rw [← zMod_7, hG]; exact (congrArg V.polynomialIdentity g.root).trans V.polynomialIdentityEqZero
    · rw [arithmeticEq_11, mapRingHomIdentity_21, derivative_map, ← zMod_7, ← zMod_7]
      rw [← hG, arithmeticEq_11, mapRingHomIdentity_21, derivative_map] at smImpl
      by_contra! e
      have := U.valuation.map_add_lt (lt a (cUImpl ha) _ (not_not.1 (mt (one _ (powBoundInProof_77 _)) e.1)))
        (lt b (cUImpl hb) _ (not_not.1 (mt (one _ (powBoundInProof_77 _)) e.2)))
      simp [smImpl] at this
    · intro a₀ m₀
      obtain ⟨a, m, rfl⟩ := (iterateAttributeLe a₀).1 m₀
      obtain ⟨n, p, hp, e⟩ := coeffEqPow_15 h.univErase_3 g (lc m)
      obtain ⟨p, rfl⟩ := mapRingHomEqG_2 p hp
      refine ⟨_, pow_mem (submoduleValuationSubring hB) n, by rw [map_pow, one _ hB hh, one_pow], _, Eq.trans ?_ (zMod_7 p)⟩
      rw [← V.redIdentity_4 (le hB), ← V.polynomialIdentityIdentity (pow_mem (le hB) n) (le m), ← e]; rfl
    · rw [V.polynomialIdentityIdentity (le hs) hyV, mul_div_cancel_left₀ _ s0]
      exact ((h.closure _ _ ⊤ (fun _ => trivial) _ t').2.2.2.1 _).1 hy P (hP _ (submoduleValuationSubring subtypeCodRestrict_2))
  rw [V.polynomialIdentityIdentity (le hs) hyV, mul_div_cancel_left₀ _ s0] at this
  obtain ⟨t, ht, e, m⟩ := this
  exact (hI ⟨t, ht⟩ m).ne e

end Arithmetic.FunctionFieldValuations.BivariateMapAddLtTheory
