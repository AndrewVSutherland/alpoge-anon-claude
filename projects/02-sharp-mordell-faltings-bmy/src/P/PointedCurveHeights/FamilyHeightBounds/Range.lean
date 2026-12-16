import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas
import P.PointedCurveHeights.FamilyHeightBounds.Den

noncomputable section
namespace Arithmetic.SmoothCurve.FamilyHeightBounds.IsAlgClosedCharZeroCondition
open Polynomial IntermediateField KaehlerDifferential NumberField Height MilnorWood

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {T g : K} {W : ValuationSubring K} {q : k[X]}

theorem valuationStrictBound_32 (h : W.valuation (T * g) < 1) : W.valuation T < 1 ∨ W.valuation g < 1 := by
  by_contra! c
  exact h.not_ge (map_mul W.valuation T g ▸ one_le_mul c.1 c.2)

theorem aevalAevalEqEvalEval (hW : Over k W) (h : T ∈ W) (hq : q ≠ 0) (l : W.valuation (aeval T q) < 1) :
    ∃ r, Irreducible r ∧ r ∣ q ∧ W.valuation (aeval T r) < 1 := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hq rfl).elim
  | unit u hu =>
    obtain ⟨s, hs⟩ := hu.exists_left_inv
    have := valuationLtOne_24 (aevalMemAdjoin hW h s) l
    rw [← map_mul, hs, map_one, map_one] at this
    exact this.false.elim
  | mul a i ha hi ih =>
    refine (valuationStrictBound_32 (map_mul (aeval T) i a ▸ l)).elim (fun l => ⟨i, hi, dvd_mul_right _ _, l⟩) fun l => ?_
    obtain ⟨r, hr, d, l⟩ := ih ha l
    exact ⟨r, hr, d.mul_left _, l⟩

theorem valuationLtOne_87 (hW : Over k W) {a c : k} (h : W.valuation (g - algebraMap k K a) < 1)
    (h' : W.valuation (T - algebraMap k K c) < 1) (m : ℕ) :
    W.valuation (g * T ^ m - algebraMap k K (a * c ^ m)) < 1 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    convert W.valuation.map_add_lt (valuationLtOne_24 (algebraMapMemV_2 hW h') ih) (valuationLtOne_24 (hW (a * c ^ m)) h') using 2
    simp only [map_mul, map_pow]; ring

theorem valuationLtOne_86 (hg : k⟮T⟯ = ⊤) (hW : Over k W) {m : ℕ} (hm : 0 < m) {c d : K}
    (inj : Function.Injective fun s : K => s • power k m (D k K T)) (l : W.valuation g < 1) (hc : c ∈ W) (e : T = g * c)
    (mvPolynomialInProof_20 : D k K g = d • D k K T) : ¬ W.valuation d < 1 := fun ld => by
  obtain ⟨d', hd', hSubtypeIdentity_3⟩ := valueNeZero_24 hg hW (e ▸ mul_mem ((W.valuation_le_one_iff _).1 l.le) hc) hc
  have h : D k K T = (d' * g + c * d) • D k K T := by
    conv_lhs => rw [e, Derivation.leibniz, mvPolynomialInProof_20, hSubtypeIdentity_3, smul_smul, smul_smul, ← add_smul, mul_comm g]
  have h2 : (d' * g + c * d) ^ m = 1 := inj (by dsimp only; rw [← smoothCurveIdentity, ← h, one_smul])
  have := pow_lt_one' (W.valuation.map_add_lt (valuationLtOne_24 hd' l) (valuationLtOne_24 hc ld)) hm.ne'
  rw [← map_pow, h2, map_one] at this
  exact this.false

theorem coeffEqRange_2 (hW : Over k W) (l : W.valuation T < 1) {n N : ℕ} {β : Fin n → k} {a : k}
    (e : g * aeval T (den β ^ N) = aeval T q) (h : W.valuation (g - algebraMap k K a) < 1) : q.coeff 0 = a := by
  have := evalEqZero_9 (a := 0) (q := q - den β ^ N * C a) hW (by simpa using l) (by
    rw [map_sub, map_mul, ← e, aeval_C, mul_comm, ← mul_sub]
    exact valuationLtOne_24 (aevalMemAdjoin hW ((W.valuation_le_one_iff _).1 l.le) _) h)
  simpa [den, eval_prod, sub_eq_zero, coeff_zero_eq_eval_zero] using this

theorem intermediateFieldEqTop (h : k⟮g⟯ = ⊤) {S : IntermediateField k K} (m : g ∈ S) : S = ⊤ :=
  eq_top_iff.2 (h ▸ adjoin_simple_le_iff.2 m)

end

variable (b : NodalFamilyLemmas.PowersChainRestrictData) {F : Type} [Field F]
include b

theorem localRingIff (C : SmoothCurve F) : ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W},
    (∀ y f, f ∈ (e y).1 ↔ f ∈ localRing y) ∧ (∀ y f, VanishesAt y f ↔ (e y).1.valuation f < 1) ∧
    (∀ x : C.Point, (e x.valuationLtOne_4).1 ∈ maximalIdealEqLog F C.field) ∧ Function.Injective (Point.valuationLtOne_4 (C := C)) ∧
      ∀ (y : C.X), ∀ u ∉ localRing y, Transcendental F u := by
  obtain ⟨-, e, he⟩ := b.dimensionInProof_2 F C
  obtain ⟨e', heImpl⟩ := b.mkHu_2 F C
  have h (x : C.Point) : (e x.valuationLtOne_4).1 = e' x := ValuationSubring.toSubring_injective ((he _).1.trans (heImpl x).symm)
  refine ⟨e, fun y f => (he y).1 ▸ Iff.rfl, fun y => (b.evalEqZero_6 F C y _ (he y).1).1, fun x => h x ▸ (e' x).2,
    fun x x' c => e'.injective (Subtype.ext (by rw [← h, ← h, c])), fun y u hu a => hu ?_⟩
  obtain ⟨c, rfl⟩ := b.dimensionInProof_14 F C u a
  exact (he y).1 ▸ (e y).2 c

theorem zMembership_19 {P : Pair F} {u : P.C.field} {f : F[X]} (h : P.LocalRingMonicCondition u f) {z : P.C.X}
    (l : VanishesAt z (aeval u f)) : z ∈ P.Δ := by
  obtain ⟨e, -, hvImpl, -⟩ := localRingIff b P.C
  obtain ⟨hg, -, m, hf⟩ := h
  simp only [hvImpl] at hf l
  have hz := aMemW (e z).2 m l
  obtain ⟨r, hr, ⟨s, hs⟩, mulMemToSubmodule⟩ := aevalAevalEqEvalEval (e z).2 hz m.ne_zero l
  have : ¬ f ∣ s := fun d => hr.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right
    (right_ne_zero_of_mul (hs ▸ m.ne_zero))).1 (by rwa [← hs, one_mul])))
  simp only [hf, not_forall] at this
  obtain ⟨y, hy, ly⟩ := this
  have natDegreeEqQ := (hf f).1 dvd_rfl y hy
  have hu := aMemW (e y).2 m natDegreeEqQ
  replace natDegreeEqQ := (valuationStrictBound_32 (by rwa [hs, map_mul] at natDegreeEqQ)).resolve_right ly
  exact e.injective (Subtype.ext (le_antisymm (expBound_46 hg (e y).2 hu (e z).2 hz hr natDegreeEqQ mulMemToSubmodule)
    (expBound_46 hg (e z).2 hz (e y).2 hu hr mulMemToSubmodule natDegreeEqQ))) ▸ hy

theorem rangeInProof_86 (M : DiscFormComparison.ArithmeticLocCondition) [NumberField F] {C : SmoothCurve F} {x : C.Point} {n m : ℕ} {y : Fin n → C.X}
    {U : C.field} {α : Fin n → F} {i j : Fin n} (hα : α j ≠ α i) (hm : 0 < m) (hU : F⟮U⟯ = ⊤)
    (hx : U ∉ localRing x.valuationLtOne_4) (hy : ∀ l, VanishesAt (y l) (U - algebraMap F _ (α l))) :
    FieldInfinitePlaceCondition x (Set.range y) m (m * diffHeight α) := by
  obtain ⟨e, he, hvImpl, hp, -, ht⟩ := localRingIff b C
  intro t s a s' a' par hs hs' fin
  have hW := (e x.valuationLtOne_4).2
  have h0 : U - algebraMap F _ (α i) ∉ (e x.valuationLtOne_4).1 := fun c => hx ((he _ _).1 (by simpa using add_mem c (hW (α i))))
  have h1 : U - algebraMap F _ (α i) ≠ 0 := fun c => h0 (c ▸ zero_mem _)
  have locInProof_64 := valuationLtOne_20 h0
  have hT : Transcendental F (U - algebraMap F _ (α i))⁻¹ := fun c =>
    ht _ _ (mt (he _ _).2 h0) (IsAlgebraic.inv_iff.1 c)
  have hg : F⟮(U - algebraMap F _ (α i))⁻¹⟯ = ⊤ := intermediateFieldEqTop hU (by
    simpa using add_mem (inv_mem (mem_adjoin_simple_self F (U - algebraMap F _ (α i))⁻¹))
      (_root_.algebraMap_mem _ (α i)))
  have hβ (l) : aeval (U - algebraMap F _ (α i))⁻¹ (1 - .C (α l - α i) * .X : F[X]) =
      (U - algebraMap F _ (α i))⁻¹ * (U - algebraMap F _ (α l)) := by
    simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]; field_simp; ring
  generalize (U - algebraMap F _ (α i))⁻¹ = T at locInProof_64 hT hg hβ
  have addMembership := (ValuationSubring.valuation_le_one_iff _ _).1 locInProof_64.le
  obtain ⟨inj, mass⟩ := (b.arithmeticSmoothCurve_2 F C m).2 T hT
  have lt := (hvImpl _ _).1 ((par t).2 ⟨1, one_mem _, (mul_one t).symm⟩)
  obtain ⟨d, hd, mvPolynomialInProof_20⟩ := valueNeZero_24 hg hW addMembership ((ValuationSubring.valuation_le_one_iff _ _).1 lt.le)
  obtain ⟨ε, hε⟩ := (hp x).2 d hd
  have ε0 : ε ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, polynomialEqMvPolynomial⟩ := (par T).1 ((hvImpl _ _).2 locInProof_64)
    exact valuationLtOne_86 hg hW hm inj.1 lt ((he _ _).2 hc) polynomialEqMvPolynomial mvPolynomialInProof_20 (by simpa using hε)
  have eq (s : C.field) : s • power F m (D F _ t) = (s * d ^ m) • power F m (D F _ T) := by
    rw [mvPolynomialInProof_20, smoothCurveIdentity, mul_smul]
  have key {s a} (h : WittVectorMvPolynomialCondition x (Set.range y) m t s a) : ∃ (p : F[X]) (N : ℕ),
      s * d ^ m * aeval T (den (fun l => α l - α i) ^ N) = aeval T p ∧ p.coeff 0 = a * ε ^ m := by
    obtain ⟨p, N, epImpl⟩ := evalIdentity_21 (g := s * d ^ m) (q := den fun l => α l - α i) hT hg fun W hW maxInProof_2 => by
      obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
      obtain rfl : (e z).1 = W := congrArg _ hz
      by_cases c : z ∈ Set.range y
      · obtain ⟨l, rfl⟩ := c
        rw [den, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), map_mul, hβ]
        exact .inr (valuationLtOne_24 (aevalMemAdjoin hW maxInProof_2 _) (valuationLtOne_24 maxInProof_2 ((hvImpl _ _).1 (hy l))))
      · have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h.1 z) c
        obtain ⟨c, hc, polynomialEqMvPolynomial⟩ := derivationEqAlgebraMap hg hW maxInProof_2
          (by rwa [show ((e z).1 : Set C.field) = localRing z from Set.ext (he z)])
        exact .inl (inj.1 ((eq s).symm.trans polynomialEqMvPolynomial) ▸ hc)
    exact ⟨p, N, epImpl, coeffEqRange_2 hW locInProof_64 epImpl (valuationLtOne_87 hW ((hvImpl _ _).1 h.2.1) hε m)⟩
  refine (infinitePlaceLeLogHeight (x := fun p : Fin n × Fin n => ε⁻¹ * (α p.1 - α p.2))
    (fun c => mul_ne_zero (inv_ne_zero ε0) (sub_ne_zero.2 hα) (congrFun c (j, i)))
    (fun v => ⟨(hs v).1.2.2, powBoundInProof_436 hα ε0 v.1 fun R hR le => ?_⟩)
    (fun v => ⟨(hs' v).1.2.2, powBoundInProof_436 hα ε0 v.1 fun R hR le => ?_⟩) fin).trans_eq
    (congrArg _ (logHeight_smul_eq_logHeight _ (inv_ne_zero ε0)))
  · obtain ⟨p, N, epImpl, e0⟩ := key (hs v).1
    rw [← e0]
    refine (v.norm_embedding_eq _).symm.trans_le (logBound_210 M hT hg v.embedding hm hR
      (fun l => (v.norm_embedding_eq _).trans_le (le l)) epImpl ?_)
    rw [← b.fieldInProof_3, mass _ _ _ _ hm (eq _).symm]
    exact (hs v).2 _ v.mk_embedding
  · obtain ⟨p, N, epImpl, e0⟩ := key (hs' v).1
    rw [← e0]
    exact idealBound_6 hT hg v.add_le hR le epImpl inj.1 (by rw [← eq]; exact (hs' v).2)

end Arithmetic.SmoothCurve.FamilyHeightBounds.IsAlgClosedCharZeroCondition
