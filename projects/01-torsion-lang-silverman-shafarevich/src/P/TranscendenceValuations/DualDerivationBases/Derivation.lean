import P.TranscendenceValuations.DualDerivationBases.UncurryL
import P.TranscendenceValuations.ProjectiveEndomorphisms.RepSubfield
import P.TranscendenceValuations.ProjectiveEndomorphisms.ArithmeticPoints
set_option autoImplicit false

namespace UniformBoundedness.idealMvPowerSeries
open ValuationHeightToolkit FunctionFieldHeights IntermediateField Filter ENNReal

noncomputable section

theorem valueEqZero_942 {L : Type} [Field L] [CharZero L] (d : Derivation ℚ L L) {a : L} (ha : IsAlgebraic ℚ a) :
    d a = 0 := by
  have hi := ha.isIntegral
  have h := d.map_aeval (minpoly ℚ a) a
  rw [minpoly.aeval, map_zero] at h
  have hs : (minpoly ℚ a).Separable := (minpoly.irreducible hi).separable
  exact (smul_eq_zero.1 h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ℚ a))

def derivationInProof_121 {L : Type} [Field L] [CharZero L] [Algebra AlgebraicClosureCarrier L]
    (hq : ∀ c : AlgebraicClosureCarrier, IsAlgebraic ℚ (algebraMap AlgebraicClosureCarrier L c)) (d : Derivation ℚ L L) : Derivation AlgebraicClosureCarrier L L :=
  Derivation.mk' ⟨⟨d, fun x y => d.map_add x y⟩, fun c x => by
    show d (c • x) = c • d x
    rw [Algebra.smul_def, d.leibniz, valueEqZero_942 d (hq c), smul_zero, add_zero, smul_eq_mul, Algebra.smul_def]⟩
    fun a b => d.leibniz a b

theorem existsSubfield_6 (σ : UltrafilterTendstoAtTopRepData) : ∃ R : Subfield σ.Q, ∀ a, a ∈ R ↔ SubmoduleMatrixCondition a := by
  refine ⟨{ carrier := {a | SubmoduleMatrixCondition a}
            mul_mem' := fun {a b} (ha : SubmoduleMatrixCondition a) (hb : SubmoduleMatrixCondition b) => show SubmoduleMatrixCondition (a * b) by
              filter_upwards [ha, hb, σ.repIdentity a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p * q, by rw [h, hp, hq, Rat.cast_mul]⟩
            one_mem' := show SubmoduleMatrixCondition (1 : σ.Q) by
              filter_upwards [σ.repEqOne] with i h
              exact ⟨1, by rw [h, Rat.cast_one]⟩
            add_mem' := fun {a b} (ha : SubmoduleMatrixCondition a) (hb : SubmoduleMatrixCondition b) => show SubmoduleMatrixCondition (a + b) by
              filter_upwards [ha, hb, σ.repIdentity_2 a b] with i ⟨p, hp⟩ ⟨q, hq⟩ h
              exact ⟨p + q, by rw [h, hp, hq, Rat.cast_add]⟩
            zero_mem' := show SubmoduleMatrixCondition (0 : σ.Q) by
              filter_upwards [σ.repEqZero_2] with i h
              exact ⟨0, by rw [h, Rat.cast_zero]⟩
            neg_mem' := fun {a} (ha : SubmoduleMatrixCondition a) => show SubmoduleMatrixCondition (-a) by
              filter_upwards [ha, σ.repIdentity_5 (f := -σ.rep a) (by rw [Germ.coe_neg, UltrafilterTendstoAtTopRepData.aIdentity_12])] with i ⟨p, hp⟩ h
              exact ⟨-p, by rw [h, Pi.neg_apply, hp, Rat.cast_neg]⟩
            inv_mem' := fun a (ha : SubmoduleMatrixCondition a) => show SubmoduleMatrixCondition a⁻¹ by
              filter_upwards [ha, σ.repIdentity_6 a] with i ⟨p, hp⟩ h
              exact ⟨p⁻¹, by rw [h, hp, Rat.cast_inv]⟩ }, fun _ => Iff.rfl⟩

theorem submoduleInProof_504 : submoduleInProof_109 := by
  intro σ T hT L _ _ _ e n D y U hc hy hU
  letI : Algebra AlgebraicClosureCarrier L := (IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] L).toRingHom.toAlgebra
  have hq : ∀ c : AlgebraicClosureCarrier, IsAlgebraic ℚ (algebraMap AlgebraicClosureCarrier L c) := fun c =>
    (Algebra.IsAlgebraic.isAlgebraic c).algHom (IsAlgClosed.lift : AlgebraicClosureCarrier →ₐ[ℚ] L)
  let D' : Fin n → Derivation AlgebraicClosureCarrier L L := fun a => derivationInProof_121 hq (D a)
  let u' : U → Fin n → L := fun β => β.1
  have hy' : ∀ a b, D' a (y b) = if a = b then 1 else 0 := hc.dual
  have hu : ∀ β, aevalInProof_3 D' (u' β) ≠ 0 := fun β => (hU β.1 β.2).1
  have alg : ∀ β i, IsAlgebraic (adjoin AlgebraicClosureCarrier (Set.range y)) (u' β i) := fun β i => by
    have h1 := hc.tb.isAlgebraic_field.isAlgebraic (u' β i)
    have hle : (adjoin ℚ (Set.range y)).toSubalgebra ≤ ((adjoin AlgebraicClosureCarrier (Set.range y)).restrictScalars ℚ).toSubalgebra :=
      fun x hx => (adjoin_le_iff.2 (subset_adjoin AlgebraicClosureCarrier (Set.range y)) :
        adjoin ℚ (Set.range y) ≤ (adjoin AlgebraicClosureCarrier (Set.range y)).restrictScalars ℚ) hx
    exact IsAlgebraic.tower_top_of_subalgebra_le hle h1
  obtain ⟨R, hR⟩ := existsSubfield_6 σ
  let z : Arithmetic.V.PointImpl L σ.Q := ⟨⊤, e.comp (Subring.subtype ⊤)⟩
  have toSubmoduleInProof : ∀ g : L, z.val g = e g := fun g => dif_pos trivial
  have hp2 : ∀ s, σ.gam ![1, e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)] ≠ ⊤ := by
    rintro (b | p)
    · exact (hT _ (hy b)).2
    · exact (hT _ ((hU p.1.1 p.1.2).2 p.2)).2
  have hp1 : ∀ o, e (elimAlg y u' o) ∈ R := by
    rintro (_ | b | p)
    · show e 1 ∈ R
      rw [map_one]; exact R.one_mem
    · exact (hR _).2 (hT _ (hy b)).1
    · exact (hR _).2 (hT _ ((hU p.1.1 p.1.2).2 p.2)).1
  have hclImpl : Subfield.closure (Set.range (elimAlg y u')) ≤ R.comap e :=
    Subfield.closure_le.2 (Set.range_subset_iff.2 fun o => hp1 o)
  let K0 : modularFormCard := modularFormCard.gen (fun _ : Fin 0 => (0 : AlgebraicClosureCarrier))
  have hT0Impl : ProjectiveDynamics.lamInProof σ (fun _ => K0) := fun C => by
    have := σ.eNNRealBound_3 (f := fun _ : σ.I => (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) *
        (1 + Real.log |(NumberField.discr K0.F : ℝ)|)) (g := fun _ => 0) (p := 1) (q := 0)
      (C := (C : ℝ) * (Module.finrank ℚ K0.F : ℝ) ^ (C + 1) * (1 + Real.log |(NumberField.discr K0.F : ℝ)|))
      zero_le_one le_rfl (.of_forall fun _ => le_of_eq (by ring))
    rw [ofReal_one, one_mul, ofReal_zero, zero_mul, nonpos_iff_eq_zero] at this
    exact this
  have hNeInProof : σ.gam (fun o => z.val (elimAlg y u' o)) ≠ ⊤ := by
    have e1 : (fun o => z.val (elimAlg y u' o)) =
        fun o : Option _ => o.elim 1 (fun s => e (Sum.elim y (fun p : U × Fin n => u' p.1 p.2) s)) := by
      funext o
      rw [toSubmoduleInProof]
      rcases o with _ | s
      · exact map_one e
      · rfl
    rw [e1]
    exact σ.gamNeTop _ hp2
  have key : σ.RepMonoCondition (fun β : U => z.val (aevalInProof_3 D' (u' β))) (fun β i => z.val (u' β i)) 0 :=
    σ.wittVectorRep hNeInProof fun ε hε => by
      obtain ⟨G, hG, h⟩ := ProjectiveDynamics.ArithmeticUnivCondition.repGtAeval ProjectiveDynamics.ArithmeticUnivCondition.arithmeticPoints_5 D' y hy' u' hu alg ε hε
      exact h σ z (fun _ => K0) hT0Impl (fun _ _ => trivial) ((eventually_all_finset G).2 fun g hg => by
        have hMulBound_24 : e g ∈ R := hclImpl (hG g hg)
        rw [toSubmoduleInProof]
        exact ((hR _).1 hMulBound_24).mono fun i ⟨q, hq⟩ => hq ▸ SubfieldClass.ratCast_mem K0.F q)
  have key2Impl : σ.RepMonoCondition (fun β : U => e (aevalInProof_3 D' (u' β))) (fun β i => e (u' β i)) 0 := by
    simpa only [toSubmoduleInProof] using key
  exact key2Impl

end

end UniformBoundedness.idealMvPowerSeries
