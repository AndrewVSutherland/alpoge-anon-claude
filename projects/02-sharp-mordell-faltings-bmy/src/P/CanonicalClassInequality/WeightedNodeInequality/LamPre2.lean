import P.CanonicalClassInequality.WeightedNodeInequality.PreImp
import P.CanonicalClassInequality.WeightedNodeInequality.ClosedOver
import P.CanonicalClassInequality.WeightedNodeInequality.ValuationEqOne
import P.CanonicalClassInequality.WeightedNodeInequality.MvPolynomial
import P.CanonicalClassInequality.WeightedNodeInequality.Prods
import P.CanonicalClassInequality.WeightedNodeInequality.LamSubIff

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

open CanonicalClassInequality.RangeBoundTopCondition LamFramesCondition

theorem singleMemAevalIdentity_2 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {ρ : ℕ} {b : Valuation Ω ℝ≥0}
    {S : FintFieldAlgRedData L} {M : EtaleCoordinates Ω F S} {P : Finset S.endInProof} {ω : Ω} {io : S.endInProof → Fin ρ} {la : Fin ρ → Ω}
    (h : OrderTacticData b M P ω io la) {V : ValuationSubring F} (hV : ValuationConditionConjCondition b V) (a : F) (j : Fin ρ) :
    a • up F (Pi.single j (1 : Ω)) ∈ aevalIdentity_2 V a (analyticAtIdentity F la) := by
  have h0 : la j ≠ 0 := fun e => by simpa [e] using h.size j
  have := submoduleMembership_6 (hV (la j)⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ (h.size j)))
    (aevalIdentityIffValuationBound (V := V) a (show _ ∈ analyticAtIdentity F la from ⟨j, rfl⟩))
  rwa [smul_comm, ← MvPolynomialLenData.algebraMapIdentity_30, ← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ h0] at this

theorem lamModel_2 : LiftDimConditionCondition_2 := by
  intro o hS hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n G k ω la τ hF hG hR hl
  obtain ⟨d₀, hd⟩ := o.parInProof_2 L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  obtain ⟨⟨J, hJImpl⟩, hs⟩ := hS L Ω F t hB hg E.X b S M hP.model P hP G k hR
  choose s hs using hs
  obtain ⟨Γ, hΓ⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G k hF hR
  set B : Finset (submoduleAddSubmonoid F ρ) := Finset.image₂ (· • ·) J (Finset.univ.image fun j => up F (Pi.single j (la j))) with hBd
  have u0 := fun β => mul_ne_zero (hR.1.ne β) (pow_ne_zero (k β) (SubmoduleLiftCondition.matrixLogNeZero (P := P) hP.model.pre β))
  have hB' : ∀ β V, ContainsNodeRingAndRatio M P β V → weierstrassPIdentity B V = aevalIdentity_2 V (G β * matrixLog M P β ^ k β) (analyticAtIdentity F la) := fun β V hV => by
    rw [weierstrassPIdentity, hBd, Finset.coe_image₂, prodEqAevalIdentity (u0 β) (hJImpl β V hV), Finset.coe_image, Finset.coe_univ, Set.image_univ, analyticAtIdentity]
  have B2Impl : ∀ g ∈ B, g.2 = 0 := fun g hg => by
    simp only [hBd, Finset.mem_image₂, Finset.mem_image] at hg
    obtain ⟨_, -, _, ⟨j, -, rfl⟩, rfl⟩ := hg
    simp [up]
  have gi : ∀ T : Finset (submoduleAddSubmonoid F ρ), valuationLtIsAlgebraic (T.image fun g => (submoduleInProof_110 g 0 0 0 : ExplicitConstantsFormCarrier Ω F ρ)) = T := fun T => by
    rw [valuationLtIsAlgebraic, Finset.image_image]
    exact Finset.image_id
  set d := (d₀.image fun i => submoduleInProof_110 0 i.s (la * i.e) i.φ) ∪ (Γ ∪ B).image fun g => (submoduleInProof_110 g 0 0 0 : ExplicitConstantsFormCarrier Ω F ρ) with hdd
  have g1 : Γ ∪ B ⊆ valuationLtIsAlgebraic d := (gi _).ge.trans (Finset.image_subset_image Finset.subset_union_right)
  have g2 : ∀ g ∈ valuationLtIsAlgebraic d, g = 0 ∨ g ∈ Γ ∨ g ∈ B := fun g hg => by
    simp only [valuationLtIsAlgebraic, hdd, Finset.mem_image, Finset.mem_union] at hg
    obtain ⟨_, ⟨i, -, rfl⟩ | ⟨g, hg, rfl⟩, rfl⟩ := hg
    exacts [.inl rfl, .inr hg]
  have valuationLtOne_3 : ∀ β ∈ P, up F (natDegreeNeEval_2 P io la β) ∈ analyticAtIdentity F la := fun β h => ⟨io β, by simp [natDegreeNeEval_2, h]⟩
  have evalIdentity_4 : ∀ β, natDegreeNeEval_2 P io la (S.topInProof β) = natDegreeNeEval_2 P io la β := fun β => by simp only [natDegreeNeEval_2, topIff_3, hA.topInProof]
  refine ⟨d, ((P.image fun β => s β • up F (natDegreeNeEval_2 P io la β)) ∪ B).image fun g => submoduleInProof_110 g 0 0 0, ⟨fun i hi => ?_, ?_⟩,
    ⟨d₀, hd, fun V => ?_, fun i hi => ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), rfl⟩⟩,
    fun β V hV => ?_, fun β V hV g hg => ?_, fun β V hV => ?_, fun β V hV => ?_⟩
  · simp only [hdd, Finset.mem_image, Finset.mem_union] at hi
    obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := hi <;> rfl
  · have e : (la * ·) '' (mvPolynomialSubring d₀ : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j)) := by
      rw [hd.hasFDerivAtIdentity.2, Set.image_insert_eq, mul_zero, ← Set.range_comp]
      congr 2
      ext j i
      by_cases h : i = j <;> simp [h]
    rw [mvPolynomialSubring, hdd, Finset.image_union, Finset.coe_union, Set.union_eq_self_of_subset_right, ← e]
    · simp [mvPolynomialSubring, Set.image_image, submoduleInProof_110]
    · have h0 : (0 : Fin ρ → Ω) ∈ (la * ·) '' (mvPolynomialSubring d₀ : Set (Fin ρ → Ω)) := e ▸ Set.mem_insert _ _
      simp only [Finset.coe_image, Set.image_image, submoduleInProof_110, mvPolynomialSubring] at h0 ⊢
      rintro _ ⟨_, -, rfl⟩
      exact h0
  · simp only [injectiveIdentity, hdd, Finset.sup_union, Finset.sup_image]
    exact sup_eq_left.2 (by simp [submoduleInProof_110])
  · rw [← (hΓ β V hV).1, show mvPolynomialPolynomial_3 d V = (valuationLtIsAlgebraic d).sup fun g => V.valuation g.2 by rw [valuationLtIsAlgebraic, Finset.sup_image]; rfl]
    refine le_antisymm (Finset.sup_le fun g hg => ?_) (Finset.sup_mono (Finset.subset_union_left.trans g1))
    obtain rfl | h | h := g2 g hg
    · simp
    · exact Finset.le_sup (f := fun g : submoduleAddSubmonoid F ρ => V.valuation g.2) h
    · simp [B2Impl g h]
  · obtain rfl | h | h := g2 g hg
    · simp
    · refine submoduleLeW ?_ ((hΓ β V hV).2 g h)
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact aevalIdentityIffValuationBound _ (Set.mem_insert _ _)
      · exact impGcongrSubset (Set.subset_insert _ _) (singleMemAevalIdentity_2 hl
          (fun _ ha => hV.1 _ (M.algebraMapMembership_3 o.k.aevalEqAlgebraMap hP.model.toValuationAlgebraMapInjRedData β ha)) _ j)
    · rw [B2Impl g h, zero_smul, sub_zero]
      exact impGcongrSubset (Set.subset_insert _ _) ((hB' β V hV).le (Submodule.subset_span h))
  · rw [← hB' β V hV, gi]
    exact le_inf (Submodule.span_mono (Finset.subset_union_right.trans g1))
      (Submodule.span_mono Finset.subset_union_right)
  · have e : ∀ β₀ ∈ P, s β₀ • up F (natDegreeNeEval_2 P io la β₀) - (if β = β₀ ∨ S.topInProof β = β₀ then G β₀ else 0) •
        up F (natDegreeNeEval_2 P io la β₀) ∈ aevalIdentity_2 V (G β * matrixLog M P β ^ k β) (analyticAtIdentity F la) := fun β₀ h =>
      sub_smul (s β₀) _ (up F (natDegreeNeEval_2 P io la β₀)) ▸ aevalIdentityMembership_2 (u0 β) (hs β₀ β V hV) (valuationLtOne_3 β₀ h)
    rw [gi, weierstrassPIdentity, Finset.coe_union, Submodule.span_union, show Submodule.span V (B : Set (submoduleAddSubmonoid F ρ)) = _ from
      hB' β V hV]
    refine le_antisymm (sup_le (Submodule.span_le.2 fun g hg => ?_) le_sup_right) (sup_le (submoduleLeW ?_) le_sup_right)
    · obtain ⟨β₀, h, rfl⟩ := Finset.mem_image.1 hg
      refine (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_left ?_)).1 (Submodule.mem_sup_right (e β₀ h))
      split_ifs with h'
      · rcases h' with rfl | rfl
        · exact aevalIdentityIffValuationBound _ rfl
        · exact aevalIdentityMembership_2 (hR.1.ne β) (hV.1 _ (hR.1.topInProof β)) (by rw [evalIdentity_4]; rfl)
      · simp
    · rintro _ rfl
      have m : ∀ β₀ ∈ P, β = β₀ ∨ S.topInProof β = β₀ → G β₀ • up F (natDegreeNeEval_2 P io la β₀) ∈ Submodule.span V
          ↑(P.image fun β => s β • up F (natDegreeNeEval_2 P io la β)) ⊔ aevalIdentity_2 V (G β * matrixLog M P β ^ k β) (analyticAtIdentity F la) := fun β₀ h h' => by
        have := e β₀ h
        rw [if_pos h'] at this
        exact (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left (Submodule.subset_span
          (Finset.mem_image_of_mem _ h)))).1 (Submodule.mem_sup_right this)
      by_cases h : β ∈ P
      · exact m β h (.inl rfl)
      by_cases h' : S.topInProof β ∈ P
      · have := hR.1.topInProof (S.topInProof β)
        rw [S.hTopIdentity, M.topIdentity_4] at this
        exact uMembership_5 (hR.1.ne _) (hV.1 _ this) (evalIdentity_4 β ▸ m _ h' (.inr rfl))
      · simp [natDegreeNeEval_2, h, h', MvPolynomialLenData.onePointIdentity_2]

theorem lamPre_2 : DimConditionCountConditionCondition_3 := by
  intro o hL L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hc hN hk hl hd
  obtain ⟨d₀, h₀, hsuImpl, hφ⟩ := hd.toLexIdentity
  obtain ⟨l1, l2Impl⟩ := hL L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam G c d₀ hF hc h₀
  have pre := hP.model.pre
  have x0 := SubmoduleLiftCondition.matrixLogNeZero (P := P) pre
  have g0Impl : ∀ β, M.gen E.X β ≠ 0 := fun β h => (o.prodEqZero.integerInProof_3 L Ω F t hB E.X b S M pre).1.1.ne β (by simp [h])
  set τ := t - algebraMap L Ω c with hτ
  have mvPowerSeriesConstantCoeff_5 : τ ≠ 0 := fun e => by
    obtain ⟨δ, h1, h2, -⟩ := hE.lift
    rw [sub_eq_zero.1 e, h2] at h1
    exact zero_ne_one h1
  have nd : ∀ β ∈ P, w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧ b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧
      b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1 := fun β h => by
    have e : M.v (S.topInProof β).1 (M.par β) = b.1 (w (io β)) := by
      rw [← pre.ext (S.topInProof β).1, ← hA.width β h, map_mul, parEqOne pre, mul_one]
    have finsuppStrictBound : b.1 (w (io β)) ≠ 0 := by
      rw [← e]
      simpa [matrixLog, h] using x0 β
    have p := (hk.pow β h).2
    refine ⟨by simpa using finsuppStrictBound, (algebraMap Ω F).injective ?_, e ▸ p, ?_, ?_⟩
    · rw [← hl.node β h, hA.width β h, map_mul, Algebra.smul_def]
    · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 finsuppStrictBound), ← e]
      exact l1 β h
    · rw [← pow_le_one_iff_of_nonneg zero_le hN.ne', p]
      exact pow_le_one₀ zero_le (pre.par β).1.2.2
  have yEqElim : ∀ j, b.1 (E.κ ⬝ᵥ Pi.single j (la j) * τ) ≤ 1 := fun j => by
    rw [dotProduct_single]
    by_cases h : ∃ β ∈ P, io β = j
    · obtain ⟨β, h, rfl⟩ := h
      obtain ⟨h1, h2, -, h4, h5⟩ := nd β h
      rw [show E.κ (io β) * la (io β) * τ = τ * E.κ (io β) / w (io β) * ω by rw [← h2]; field_simp, map_mul]
      exact mul_le_one' h4 h5
    · rw [hl.one j fun β h1 h2 => h ⟨β, h1, h2⟩, mul_one, mul_comm]
      exact hc.base j
  have evalIdentity : ∀ e ∈ mvPolynomialSubring d, e ∈ tailGt b.1 d := fun e he i hi => by
    rw [hd.hasFDerivAtIdentity.1 i hi, one_smul]
    exact Submodule.subset_span he
  have e1 : analyticAtIdentity F la ⊆ up F '' tailGt b.1 d := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, evalIdentity _ (hd.hasFDerivAtIdentity.2.ge (.inr ⟨j, rfl⟩)), rfl⟩
  refine ⟨fun V hV => ?_, c, fun v hvImpl => ?_⟩
  swap
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (hd.hasFDerivAtIdentity.2.ge (Set.mem_insert _ _))
    have := hvImpl i hi
    rw [hd.hasFDerivAtIdentity.1 i hi, one_smul, hd.hasFDerivAtIdentity.2] at this
    clear hvImpl
    induction this using Submodule.span_induction with
    | mem e he =>
      obtain rfl | ⟨j, rfl⟩ := he
      exacts [by simp, yEqElim j]
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, add_mul]; exact b.1.map_add_le hx hy
    | smul a x _ hx => rw [Subring.smul_def, dotProduct_smul, smul_eq_mul, mul_assoc, map_mul]; exact mul_le_one' a.2 hx
  obtain ⟨β, hβ⟩ : ∃ β, ContainsNodeRingAndRatio M P β V := by
    obtain ⟨β, h⟩ := o.prodEqZero.centre L Ω F t hB E.X b S M pre V hV
    rcases V.mem_or_inv_mem (matrixLog M P (S.topInProof β) / matrixLog M P β) with h' | h'
    · exact ⟨β, h, h'⟩
    · exact ⟨S.topInProof β, by rwa [M.topIdentity_4], by rwa [S.hTopIdentity, ← inv_div]⟩
  have sl : matrixIdentity_217 E d₀ ⊆ matrixIdentity_217 E d := fun _ ⟨i, hi, e⟩ => (hφ i hi).elim fun j h => ⟨j, h.1, by rw [h.2, e]⟩
  have xV := ArithmeticCondition_114.matrixLogMemV_3 hP hβ.1 β (.inl rfl)
  have lieSubalgebraLieSpan : ∀ (a a' : F) e, a' ≠ 0 → a * algebraMap Ω F (E.κ ⬝ᵥ e * τ) / a' ∈ V →
      a • toFunMatrixZMod E.κ (up F e) ∈ aevalIdentity_2 V a' (matrixIdentity_217 E d) := fun a a' e h0 h => by
    convert aevalIdentityMembership_2 h0 h (sl (l2Impl β V hβ.1).1) using 1
    rw [← map_smul, matrixZModIdentity_6, MeasurableSpaceMeasureCondition_4.matrixZModEqAlgebraMap_3]
    simp [mul_assoc, mvPowerSeriesConstantCoeff_5]
  obtain ⟨z, m, z1Impl, m1, z2Impl, powMemAddSubmonoid, prodEqMul⟩ : ∃ z m : F, z ^ N * (matrixLog M P β ^ k β) ^ 2 ∈ V ∧ m ^ N / matrixLog M P β ^ k β ∈ V ∧
      (matrixLog M P β ^ 2)⁻¹ • up F (natDegreeNeEval_2 P io (1 : Fin ρ → Ω) β) = z • up F (natDegreeNeEval_2 P io la β) ∧
      z * algebraMap Ω F (E.κ ⬝ᵥ natDegreeNeEval_2 P io la β * τ) ∈ V ∧ matrixZMod E.κ (up F (natDegreeNeEval_2 P io la β)) ∈ aevalIdentity_2 V m (matrixIdentity_217 E d) := by
    by_cases h : β ∈ P ∨ S.topInProof β ∈ P
    swap
    · exact ⟨0, 0, by simp [hN.ne'], by simp [hN.ne'], by simp [natDegreeNeEval_2, h, MvPolynomialLenData.onePointIdentity_2], by simp,
        by simp [natDegreeNeEval_2, h, MvPolynomialLenData.onePointIdentity_2, ← matrixZModIdentity_6]⟩
    obtain ⟨⟨h1, h2, h3, h4, -⟩, h6Impl, h7⟩ : (w (io β) ≠ 0 ∧ la (io β) * w (io β) = ω ∧
        b.1 ω ^ N = b.1 (w (io β)) ^ k β ∧ b.1 (τ * E.κ (io β) / w (io β)) ≤ 1 ∧ b.1 ω ≤ 1) ∧ ω ≠ 0 ∧
        algebraMap Ω F (w (io β)) = matrixLog M P β * matrixLog M P (S.topInProof β) := by
      simp only [matrixLog, topIff_3, h, if_true]
      rcases h with h | h
      · exact ⟨nd β h, (hk.pow β h).1, (hA.width β h).symm⟩
      · exact ⟨by simpa [hA.topInProof, hk.topInProof] using nd _ h, (hk.pow _ h).1,
          by simpa [hA.topInProof, S.hTopIdentity, mul_comm] using (hA.width _ h).symm⟩
    have u1 := hV (ω ^ N / w (io β) ^ k β) (by simp [h3, h1])
    have primrecGtUnpair := hV (w (io β) ^ k β / ω ^ N) (by simp [h3, h1])
    have wittVector := hV _ h4
    have a0 : algebraMap Ω F (la (io β)) ≠ 0 := by simpa using left_ne_zero_of_mul (h2 ▸ h6Impl)
    have := x0 β
    have := x0 (S.topInProof β)
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (hk.one β).2
    simp only [← h2, map_div₀, map_pow, map_mul, h7] at u1 primrecGtUnpair wittVector
    refine ⟨(matrixLog M P β ^ 2 * algebraMap Ω F (la (io β)))⁻¹, algebraMap Ω F ω, ?_, ?_, ?_, ?_, ?_⟩
    · convert mul_mem primrecGtUnpair (pow_mem hβ.2 e) using 1
      simp only [inv_pow, mul_pow, div_pow]
      field_simp
      ring
    · convert mul_mem u1 (pow_mem (ArithmeticCondition_114.matrixLogMemV_3 hP hβ.1 _ (.inr rfl)) (k β)) using 1
      simp only [← h2, map_mul, h7, mul_pow]
      field_simp
    · ext j
      · by_cases h' : j = io β <;> simp [up, natDegreeNeEval_2, h, h']
        field_simp
      · simp [up]
    · convert mul_mem wittVector hβ.2 using 1
      simp only [natDegreeNeEval_2, h, if_true, dotProduct_single, map_mul]
      field_simp
    · rw [← one_smul F (matrixZMod _ _)]
      refine lieSubalgebraLieSpan 1 _ _ (by simpa using h6Impl) ?_
      convert wittVector using 1
      simp only [natDegreeNeEval_2, h, if_true, dotProduct_single, map_mul, ← h2, h7]
      field_simp
  have u0 := mul_ne_zero (hG.rangeEqTop.ne β) (pow_ne_zero (k β) (x0 β))
  have valuationLtOne_3 : natDegreeNeEval_2 P io la β ∈ mvPolynomialSubring d := hd.hasFDerivAtIdentity.2.ge <| by
    unfold natDegreeNeEval_2
    split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl rfl]
  refine ⟨G β, matrixLog M P β ^ k β, z, m, natDegreeNeEval_2 P io la β, (lam β, 1), hG.rangeEqTop.ne β, pow_ne_zero _ (x0 β),
    by rw [hsuImpl, h₀.size β V hβ.1], ?_, evalIdentity _ valuationLtOne_3, ⟨1, _, valuationLtOne_3, (one_smul _ _).symm⟩, pow_mem xV _, z1Impl, m1, rfl,
    fun g hg => impGcongrSubset (Set.insert_subset_insert e1) (z2Impl ▸ hd.sec β V hβ g hg), fun g hg => ?_, prodEqMul,
    fun v hvImpl => ((hd.sub β V hβ).le.trans (sup_le le_sup_left ((impGcongrSubset e1).trans le_sup_right)))
      (Submodule.subset_span hvImpl),
    Submodule.mem_sup_left ((hd.sub β V hβ).ge (Submodule.mem_sup_left (aevalIdentityIffValuationBound _ rfl)))⟩
  · rw [hd.top β V hβ, mapDomainEqDegree, ← o.parInProof_5 L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1, mul_comm (G β), map_div₀]
    have : V.valuation (M.gen E.X β) ≠ 0 := by simpa using g0Impl β
    field_simp
  · rw [← sub_add_cancel g (g.2 • (lam β, 1)), ← matrixZModIdentity_6, map_add, map_smul]
    refine add_mem (uMembership_6 _ ?_ (z2Impl ▸ hd.sec β V hβ g hg))
      (uMembership_8 _ (fun s hs => aevalIdentityMembership_2 u0 ?_ (sl hs)) (l2Impl β V hβ.1).2)
    · rintro _ (rfl | ⟨j, rfl⟩)
      · rw [map_smul, smul_smul]
        exact lieSubalgebraLieSpan _ _ _ u0 (by rwa [mul_assoc, mul_div_cancel_left₀ _ u0])
      · exact lieSubalgebraLieSpan _ _ _ u0 (by rw [mul_div_cancel_left₀ _ u0]; exact hV _ (yEqElim j))
    · obtain ⟨i, hi, rfl⟩ := MonoFamIsClosedIInterData.sIdentity_33 hg
      rw [← div_div_eq_mul_div, ← comapIffValuation_5 V (div_ne_zero u0 (g0Impl β)), ← hd.top β V hβ]
      exact Finset.le_sup (f := fun i : ExplicitConstantsFormCarrier Ω F ρ => V.valuation i.g.2) hi

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
