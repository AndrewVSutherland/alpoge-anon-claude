import P.FunctionFieldValuations.LaurentExpansions.AevalAevalMemGen
import P.FunctionFieldValuations.LaurentExpansions.SmoothSmoothBijContDiffOnData

namespace Arithmetic.FunctionFieldValuations.AevalAevalCImageSubsetNonunitsTheory
open AlgebraicFunctionFields.V IsLocalRing Module Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {m : ℕ} {Q : Fin m → valuationSubringInProof K L}
  {d : Derivation K L L} {C : Dv K L} {f η : L} {n : ℕ} {e : Fin n → L}

theorem SmoothSmoothBijContDiffOnData.algebraicIndependentEqZero (H : SmoothSmoothBijContDiffOnData W Q d C f η) : Transcendental K f := H.powDvdIdeal.elim fun ν _ => ν.tr

theorem aIdentity_22 {R : Subring K} (e : Fin n → L) (i : Fin n) : OfEquivEquivCondition R e (e i) :=
  ⟨Pi.single i 1, fun j => by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by
    simp [Pi.single_apply]⟩

variable [IsAlgClosed K] [submoduleInProof_4 K L]

theorem SmoothSmoothBijContDiffOnData.ringHomIffBind (H : SmoothSmoothBijContDiffOnData W Q d C f η) (y : L) :
    η * y ∈ pImpl (16 • (C + ∑ j, mvPolynomialEqAeval (Q j))) ↔ y ∈ pImpl (2 • (natDegreeBound K f)⁻) := by
  rcases eq_or_ne y 0 with rfl | y0Impl
  · simp
  · rw [addIff_4 y0Impl, addIff_4 (mul_ne_zero H.ne y0Impl), mulEqEval H.ne y0Impl, ← H.div, add_comm (natDegreeBound K η) (natDegreeBound K y), add_assoc]

theorem maxIdentity_20 {P : valuationSubringInProof K L} (hP : P.1 f ≤ 1) : (2 • (natDegreeBound K f)⁻) P = 0 := by
  have := (P.vAddIffValuation f).2 hP
  rw [← valuationIdentityIdentity_3] at this
  simp [negPart_def, this]

theorem SmoothSmoothBijContDiffOnData.fieldEqRange (H : SmoothSmoothBijContDiffOnData W Q d C f η) : MonicSubalgebraMetricCondition W d 16 (C + ∑ j, mvPolynomialEqAeval (Q j)) f η :=
  ⟨H.unit, fun P hP => by
    rw [eq_neg_iff_add_eq_zero, ← valuationIdentityIdentity_3, ← Finsupp.add_apply, H.div, maxIdentity_20 hP]⟩

variable [CharZero K] (h : GenerateGenerateContractData) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem xMemSubring_7 (tr : Transcendental K f) {x : L} (hx : x ∈ pImpl (2 • (natDegreeBound K f)⁻))
    (hV : ∀ V ∈ isReducedCompleteOrthogonal W f, x ∈ V.V) : x ∈ subringInProof_23 W.toSubring f := by
  obtain ⟨-, -, -, a, b, -⟩ := h.closure K L W hW f tr
  refine (b x).2 ⟨(a x).2 fun P hP => ?_, hV⟩
  have := withZeroIff.1 hx P
  rwa [maxIdentity_20 hP] at this

theorem SmoothSmoothBijContDiffOnData.genEqSubring (H : SmoothSmoothBijContDiffOnData W Q d C f η) (hs : ∀ y, OfEquivEquivCondition W.toSubring e y ↔
    y ∈ pImpl (16 • (C + ∑ j, mvPolynomialEqAeval (Q j))) ∧ ∀ V ∈ isReducedCompleteOrthogonal W f, y / η ∈ V.V) :
    gen W.toSubring (Set.range fun i => e i / η) = subringInProof_23 W.toSubring f := by
  obtain ⟨ν, -, deg⟩ := H.powDvdIdeal
  refine le_antisymm (genBound.2 ⟨fun a ha => genLeSubring _ _ (algebraMapMemGen ha), ?_⟩)
    ((h.generate K L W hW f m Q ν deg).trans (genBound.2 ⟨fun a ha => algebraMapMemGen ha, fun x hx => ?_⟩))
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, b⟩ := (hs _).1 (aIdentity_22 e i)
    exact xMemSubring_7 h hW ν.tr ((H.ringHomIffBind _).1 (by rwa [mul_div_cancel₀ _ H.ne])) b
  · obtain ⟨a, ha, c⟩ := (hs (η * x)).2 ⟨(H.ringHomIffBind x).2 hx.1, by
      rw [mul_div_cancel_left₀ _ H.ne]; exact hx.2⟩
    have : x = ∑ i, algebraMap K L (a i) * (e i / η) := by
      rw [← mul_div_cancel_left₀ x H.ne, c, Finset.sum_div]
      simp only [Algebra.smul_def, mul_div_assoc]
    rw [this]
    exact sum_mem fun i _ => mul_mem (algebraMapMemGen (ha i)) (genMembership ⟨i, rfl⟩)

theorem subEqSubmoduleSystem (tr : Transcendental K f) {s : Set L} (hs : gen W.toSubring s = subringInProof_23 W.toSubring f) :
    subringInProof_23 (⊤ : Subring K) f ≤ gen (⊤ : Subring K) s := fun x hx => by
  obtain ⟨fin, -, -, -, b, -⟩ := h.closure K L W hW f tr
  have : ∀ V : OrderEmbOfFinCondition L W, ∃ a ∈ W, a ≠ 0 ∧ algebraMap K L a * x ∈ V.V := fun V => by
    by_cases c : x ∈ V.V
    · exact ⟨1, one_mem _, one_ne_zero, by simpa using c⟩
    obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 V).2.1 x
    have sumLeMul : a ∉ W := by rwa [← V.above, ← V.V.valuation_le_one_iff, ← ha, V.V.valuation_le_one_iff]
    have a0 : a ≠ 0 := fun z => sumLeMul (z ▸ zero_mem _)
    refine ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left sumLeMul, inv_ne_zero a0, (V.V.valuation_le_one_iff _).1 ?_⟩
    rw [map_mul, ha, ← map_mul, ← map_mul, inv_mul_cancel₀ a0]
    simp
  choose a artinLSeriesCutOutInWeight_3 a0 ha using this
  have p0 : ∏ V ∈ fin.toFinset, a V ≠ 0 := Finset.prod_ne_zero_iff.2 fun V _ => a0 V
  have : algebraMap K L (∏ V ∈ fin.toFinset, a V) * x ∈ subringInProof_23 W.toSubring f := by
    refine (b _).2 ⟨mul_mem (genLeSubring _ _ (algebraMapMemGen trivial)) hx, fun V hV => ?_⟩
    rw [← Finset.prod_erase_mul _ _ (fin.mem_toFinset.2 hV), map_mul, mul_assoc]
    exact mul_mem ((V.above _).2 (prod_mem fun V _ => artinLSeriesCutOutInWeight_3 V)) (ha V)
  have := mul_mem (algebraMapMemGen (a := (∏ V ∈ fin.toFinset, a V)⁻¹) (Subring.mem_top _))
    (genBound_2 le_top subset_rfl (hs.ge this))
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ p0, map_one, one_mul] at this

theorem SmoothSmoothBijContDiffOnData.valuationIdentity_6 (hd : d ≠ 0) (hC : ValuationSubringValuationIdentity d C) (H : SmoothSmoothBijContDiffOnData W Q d C f η) : ∃ s : Finset (EtaleCoordinates K L m),
    (∀ c ∈ s, c.φ = f ∧ c.AlgebraMapHahnSeriesCondition W ⊤ ∧ c.ValuationCondition W.toSubring Q ∧ SubringCondition_4 (c.ring W.toSubring) (η / c.valuationBound_8 Q d ^ 16)) ∧
      ∃ β : EtaleCoordinates K L m → L, (∀ c, β c ∈ subringInProof_23 W.toSubring f) ∧ ∑ c ∈ s, β c * c.val c.h = 1 := by
  obtain ⟨ν, t, -⟩ := H.powDvdIdeal
  let S : Set (EtaleCoordinates K L m) := {c | c.φ = f ∧ c.AlgebraMapHahnSeriesCondition W ⊤ ∧ c.ValuationCondition W.toSubring Q ∧
    SubringCondition_4 (c.ring W.toSubring) (η / c.valuationBound_8 Q d ^ 16)}
  have const : ∀ a ∈ W, algebraMap K L a ∈ subringInProof_23 W.toSubring f := fun a ha => genLeSubring _ _ (algebraMapMemGen ha)
  have mem : ∀ c ∈ S, c.val c.h ∈ subringInProof_23 W.toSubring f := by
    rintro c ⟨rfl, c₁, c₂, -⟩
    exact aevalAevalMemGen c (genLeSubring _ _ (genMembership rfl)) c₁.1 fun i j => const _ (c₂.coeff i j).2
  let v : EtaleCoordinates K L m → subringInProof_23 W.toSubring f := fun c => if hc : c ∈ S then ⟨_, mem c hc⟩ else 0
  have hvImpl : ∀ c ∈ S, (v c : L) = c.val c.h := fun c hc => by simp only [v, dite_eq_left hc]
  have top : Ideal.span (v '' S) = ⊤ := by
    by_contra ne
    obtain ⟨U₀, le, hU₀⟩ := Ideal.image_subset_nonunits_valuationSubring _ ne
    obtain ⟨U, differentiableOnIdentity, hU⟩ := valuationLtOne_12 (W := W) U₀ fun a ha => le (const a ha)
    have lt : ∀ c ∈ S, U.valuation (c.val c.h) < 1 := fun c hc =>
      hU _ (U₀.mem_nonunits_iff.1 (hU₀ ⟨v c, Ideal.subset_span ⟨c, hc, rfl⟩, hvImpl c hc⟩))
    obtain ⟨c, p, c₁, hp, c₂, c₃⟩ := h.signIdentity K L W hW f m Q ν t d C hd hC 16 η H.fieldEqRange
    have := lt c ⟨c₁, c₃⟩
    rw [c₂, EtaleCoordinates.val, aevalAeval_C, c₁] at this
    obtain ⟨a, artinLSeriesCutOutInWeight_3, ha⟩ := sIdentity_4 (W := W) U hp (fun i => by simpa [c₂] using (c₃.2.1.coeff 0 i).2) this
    obtain ⟨c, c₁, c₂, c₃⟩ := (h.valuationConditionIff K L W hW f m Q ν t d C hd hC).2.2 16 η H.fieldEqRange U differentiableOnIdentity
      (fun c => ha.not_ge (c.2 a)) (by
        simpa using add_mem ((U.valuation_le_one_iff _).1 ha.le) ((differentiableOnIdentity a).2 artinLSeriesCutOutInWeight_3))
    have hc : c ∈ S := ⟨c₁, ⟨c₂.1, c₂.2.1, fun _ _ => trivial⟩, c₃⟩
    exact (lt c hc).ne (valuationEqOne_11 c₃.1.ne ((U.valuation_le_one_iff _).1 (lt c hc).le)
      (c₂.2.2 (genMembership (by simp))))
  obtain ⟨s, hs, β, hβ⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 ((Ideal.eq_top_iff_one _).1 top)
  refine ⟨s, fun c hc => hs hc, fun c => if hc : c ∈ s then β ⟨c, hc⟩ else 0, fun c => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [Subtype.prop _, zero_mem _]
  · have := congrArg (Subring.subtype _) hβ
    rw [map_sum, map_one] at this
    rw [← this, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun c _ => by simp [hvImpl c (hs c.2)]

theorem evalIdentity_3 (tr : Transcendental K f) (he : ∀ i, e i ∈ subringInProof_23 W.toSubring f)
    (hi : LinearIndependent (ResidueField W) fun i (V : isReducedCompleteOrthogonal W f) => V.1.polynomialIdentity (e i)) :
    ∃ (γ : Fin n → L) (p : Fin n → Fin n → K[X]) (i : Fin n → ℕ), (∀ a, γ a ∈ subringInProof_23 W.toSubring f) ∧
    (∀ a a', TraceAevalCondition f (e a * γ a') (p a a')) ∧
      SubringCondition_4 W.toSubring (Matrix.of fun a a' => (p a a').coeff (i a')).det := by
  obtain ⟨-, -, -, -, b, T, -⟩ := h.closure K L W hW f tr
  choose p hp pW using fun (a : Fin n) (γ : subringInProof_23 W.toSubring f) => T _ (mul_mem (he a) γ.2)
  let w : subringInProof_23 W.toSubring f × ℕ → Fin n → W := fun x a => ⟨(p a x.1).coeff x.2, pW _ _ _⟩
  obtain ⟨σ, hσ⟩ := mDvdD (fun x a => residue W (w x a)) fun c hc => by
    choose c' hc' using fun a => residue_surjective (c a)
    have small := (h.frame K L W hW f tr).2.1 (∑ a, algebraMap K L (c' a) * e a)
      (sum_mem fun a _ => mul_mem (genLeSubring _ _ (algebraMapMemGen (c' a).2)) (he a)) fun β hβ q i hq => by
        have : q = ∑ a, (c' a : K) • p a ⟨β, hβ⟩ := by
          refine transcendental_iff_injective.1 tr ?_
          rw [← hq, map_sum, Finset.sum_mul, map_sum, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, ← hp, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul_of_tower]
          rfl
        have z := hc (⟨β, hβ⟩, i)
        simp only [← hc', ← map_mul, ← map_sum] at z
        rw [residue_eq_zero_iff, W.valuation_lt_one_iff] at z
        simpa [this, w] using z
    refine funext (Fintype.linearIndependent_iff.1 hi c (funext fun V => ?_))
    have eVImpl := fun a => ((b _).1 (he a)).2 V.1 V.2
    have := (V.1.aevalAevalEqZero ((V.1.V.valuation_le_one_iff _).1 (small V.1 V.2).le)).2 (small V.1 V.2)
    have e' : ∑ a, algebraMap K L (c' a) * e a = (∑ a, V.1.mvPolynomialIdentity_12 (c' a) * ⟨e a, eVImpl a⟩ : V.1.V) := by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl
    rw [e', V.1.polynomialIdentityEqResidue_4, map_sum] at this
    rw [Finset.sum_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans this
    rw [Pi.smul_apply, Algebra.smul_def, map_mul, ← hc', V.1.polynomialIdentityEqResidue_3 (eVImpl a)]
    rfl
  refine ⟨fun a => (σ a).1, fun a a' => p a (σ a').1, fun a => (σ a).2, fun a => (σ a).1.2, fun a a' => hp _ _, ?_⟩
  let M : Matrix (Fin n) (Fin n) W := .of fun a a' => w (σ a') a
  have u : IsUnit M.det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det]; exact hσ
  have e' : (Matrix.of fun a a' => (p a (σ a').1).coeff (σ a').2).det = (M.det : K) := (W.subtype.map_det M).symm
  have v := (W.valuation_eq_one_iff _).1 u
  rw [e']
  exact ⟨fun z => by simp [z] at v, M.det.2, (W.valuation_le_one_iff _).1 (by rw [map_inv₀, v, inv_one])⟩

end Arithmetic.FunctionFieldValuations.AevalAevalCImageSubsetNonunitsTheory
