module

public import P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses
public import P.Framework.DyadicCycleBound.EqualityGadgets.ImpIntermediateField
public import P.Framework.DyadicCycleBound.EqualityGadgets.GateOneLeTwo

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable {V K : Type} [CommRing K]

def rowCoordinates (row : Bool) (a b : Bool → V) : Fin 4 → V :=
  ![a true, cond row b a false, b true, cond row a b false]

lemma prod_four_eq_prod_bool_pairs (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (condSide row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, Fintype.prod_bool, condSide] <;> ring

def cutAndInteriorCoordinates (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma cutAndInteriorCoordinates_apply (row sd b c : Bool) (cut int : Bool → V) :
    cutAndInteriorCoordinates row cut int (condInProof_2 (condSide row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_over_cut_and_interior_coordinates [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (cutAndInteriorCoordinates row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun p : (Bool → V) × (Bool → V) => cutAndInteriorCoordinates row p.1 p.2) ?_ _ _
    fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2
    ⟨fun u => (fun b => u (cond row (cond b 1 0) (cond b 3 2)),
    fun b => u (cond row (cond b 3 2) (cond b 1 0))), fun p => ?_, fun u => ?_⟩
  · cases row <;> ext b <;> cases b <;> rfl
  · funext i; fin_cases i <;> cases row <;> rfl

lemma sum_over_option_assignments {A B : Type} [Fintype V] [Fintype A] [Fintype B]
    (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p o => o.elim p.1 fun q => p.2 q.1 q.2,
    fun z => (z none, fun a b => z (some (a, b))), fun _ => rfl,
    fun z => funext fun o => by cases o <;> rfl⟩ _ _ fun _ => rfl

lemma exists_encoding_supported_assignments {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (TwoNegPosLieSubalgebraData : O → Prop)
    (h : card {o // TwoNegPosLieSubalgebraData o} = card M) : ∃ fractionRingAlgebraMap : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ TwoNegPosLieSubalgebraData o → z o = 0) →
        ∑ z, f z = ∑ θ : M → V, f fun o => (fractionRingAlgebraMap o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  let fractionRingAlgebraMap : O → Option M := fun o => if hc : TwoNegPosLieSubalgebraData o then some (e ⟨o, hc⟩) else none
  refine ⟨fractionRingAlgebraMap, fun f hf => Eq.symm (Fintype.sum_of_injective (fun θ o => (fractionRingAlgebraMap o).elim 0 θ)
    (fun θ θ' hθ => funext fun m => by simpa [fractionRingAlgebraMap, (e.symm m).2] using congrFun hθ (e.symm m))
    _ f (fun z hz => ?_) fun _ => rfl)⟩
  by_contra h0
  refine hz ⟨fun m => z (e.symm m), funext fun o => ?_⟩
  by_cases hc : TwoNegPosLieSubalgebraData o
  · simp [fractionRingAlgebraMap, hc]
  · simp [fractionRingAlgebraMap, hc, hf z h0 o hc]

lemma prod_sum_eq_sum_prod_of_unique_support {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') :
    ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  by_cases hz : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c₀, v₀, h₀⟩ := hz
    have hc (c v) (hc : c ≠ c₀) : Φ c v = 0 := by_contra fun h' => hc (h c c₀ v v₀ h' h₀)
    rw [Fintype.sum_eq_single c₀ fun c hc' => prod_eq_zero (mem_univ v₀) (hc c v₀ hc')]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c₀ fun c => hc c v
  · push_neg at hz
    simp [hz, zero_pow, Fintype.card_ne_zero]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool}
  {ψ : (Fin 4 → Fin 4 → submoduleInProof_6 l) → submoduleInProof_3}

def ElimRowCondition (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → submoduleInProof_6 l) → submoduleInProof_3) :
    Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → submoduleInProof_6 l) → submoduleInProof_3, (∀ sd, GateCondition D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (condSide row sd p.1) p.2) θ)

lemma ElimRowCondition.mono {s' : ℕ} (h : ElimRowCondition D j s row M ψ) (hs : s ≤ s') : ElimRowCondition D j s' row M ψ := by
  obtain ⟨B, hB, hψ⟩ := h
  exact ⟨B, fun sd => (hB sd).mono hs, hψ⟩

lemma ElimRowCondition.inlGt (h : ElimRowCondition D j s row M ψ) :
    GateCondition D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → submoduleInProof_6 l =>
      ψ fun v t => a (v, t) := by
  obtain ⟨B, hB, hψ⟩ := h
  refine ((GateCondition.mprInProof (B := M) (GateCondition.inlMemInr (J := Bool) fun sd => (hB sd).comp
    (t := fun y : Fin 4 × Fin 4 ⊕ M → submoduleInProof_6 l =>
      Sum.elim (fun p => y (.inl (condSide row sd p.1, p.2))) fun m => y (.inr m))
    fun i => ?_)).mono (by simp)).congr fun a => hψ _
  rcases i with p | m <;> exact ElimCondition_6.existsArithmeticAbelianHeights _

lemma ElimRowCondition.rowInProof_3 (h : GateCondition D j s fun a : Fin 4 × Fin 4 → submoduleInProof_6 l => ψ fun v t => a (v, t))
    (hM : card M = 8) :
    ElimRowCondition D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  refine ⟨fun sd y => cond sd (adjoinEqTop (∀ m, y (.inr m) = y (.inl (q.symm m))))
      (ψ (rowCoordinates row (fun b t => y (.inl (b, t))) fun b t => y (.inr (q (b, t))))),
    fun sd => ?_, fun x => ?_⟩
  · cases sd
    · refine (h.comp (t := fun (y : Bool × Fin 4 ⊕ M → submoduleInProof_6 l) p =>
        rowCoordinates row (fun b t => y (.inl (b, t))) (fun b t => y (.inr (q (b, t)))) p.1 p.2)
        fun i => ?_).mono (by omega)
      rcases i with ⟨v, t⟩
      fin_cases v <;> cases row <;> exact ElimCondition_6.existsArithmeticAbelianHeights _
    · exact (GateCondition.eq _ _).mono (by simp [hM])
  · simp [adjoinEqTop, ← funext_iff]
    exact congrArg ψ (by funext v; fin_cases v <;> cases row <;> rfl)

abbrev elimInProof_6 := Option (Fin 4 ⊕ Bool × Fin 5)
def idealSpan {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : elimInProof_6 → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def isPullbackSpec_2 (B : Fin 4 → (elimInProof_6 → submoduleInProof_6 l) → submoduleInProof_3) (x : Fin 4 → Fin 4 → submoduleInProof_6 l) : submoduleInProof_3 :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → submoduleInProof_6 l, ∏ v, B v (idealSpan θ (x v) fun c => u (condInProof_2 v c))

def rowIdealSpan (B : Fin 4 → (elimInProof_6 → submoduleInProof_6 l) → submoduleInProof_3) (row sd : Bool) (x : Bool × Fin 4 → submoduleInProof_6 l)
    (z : Option (Bool × Fin 5) → submoduleInProof_6 l) : submoduleInProof_3 :=
  ∑ i : Fin 5 → submoduleInProof_6 l, ∏ b, B (condSide row sd b)
    (idealSpan (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (elimInProof_6 → submoduleInProof_6 l) → submoduleInProof_3}

omit [Val] in
lemma rowIdentity_12 (row : Bool) (x : Fin 4 → Fin 4 → submoduleInProof_6 l) :
    isPullbackSpec_2 B x = ∑ z, ∏ sd, rowIdealSpan B row sd (fun p => x (condSide row sd p.1) p.2) z := by
  simp only [isPullbackSpec_2, rowIdealSpan, Fintype.prod_sum]
  simp_rw [sum_over_cut_and_interior_coordinates row, prod_four_eq_prod_bool_pairs row, cutAndInteriorCoordinates_apply]
  rw [sum_over_option_assignments]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => ?_
  exact Finset.sum_congr (by congr!) fun _ _ => rfl

lemma rowGt_3 (hB : ∀ v, GateCondition D j s (B v)) (fractionRingAlgebraMap : Option (Bool × Fin 5) → Option M)
    (row sd : Bool) :
    GateCondition D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → submoduleInProof_6 l =>
      rowIdealSpan B row sd (fun p => a (.inl p)) fun o => (fractionRingAlgebraMap o).elim 0 fun m => a (.inr m) := by
  refine ((GateCondition.mprInProof (B := Fin 5) (GateCondition.inlMemInr (J := Bool) fun b => (hB (condSide row sd b)).comp
    (t := fun y : (Bool × Fin 4 ⊕ M) ⊕ Fin 5 → submoduleInProof_6 l =>
      idealSpan ((fractionRingAlgebraMap none).elim 0 fun m => y (.inl (.inr m)))
      (fun t => y (.inl (.inl (b, t)))) fun c => if c = row then fun q => y (.inr q)
        else fun q => (fractionRingAlgebraMap (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m)))
    fun i => ?_)).mono (by simp)).congr fun a => rfl
  rcases i with _ | (t | ⟨_ | _, q⟩) <;> cases row <;>
    first | exact ElimCondition_6.existsArithmeticAbelianHeights _ | exact ElimCondition_6.opt _ _

omit [Val] in
lemma valueEqZero_653 {aevalIff_3 : Fin 5 → Prop}
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ aevalIff_3 q → y (some (.inr (!row, q))) = 0)
    {x z} (h : rowIdealSpan B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ aevalIff_3 q) :
    z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (fun h' => hi (prod_eq_zero (mem_univ (!t)) h')) q hq
  cases row <;> cases t <;> simpa [idealSpan] using this

lemma ElimRowCondition.aevalEqRange (hB : ∀ v, GateCondition D j s (B v)) (aevalIff_3 : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ aevalIff_3 q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, aevalIff_3 p.2} = card M) :
    ElimRowCondition D j (5 * 2 ^ l + 2 * s) row M (isPullbackSpec_2 B) := by
  obtain ⟨fractionRingAlgebraMap, hrd⟩ := exists_encoding_supported_assignments (V := submoduleInProof_6 l) (K := submoduleInProof_3) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, aevalIff_3 p.2) (by convert hM)
  refine ⟨_, fun sd => rowGt_3 hB fractionRingAlgebraMap row sd,
    fun x => (rowIdentity_12 row x).trans (hrd _ fun z hz o hc => ?_)⟩
  rcases o with _ | ⟨t, q⟩
  · simp at hc
  · have hf : rowIdealSpan B row false (fun p => x (condSide row false p.1) p.2) z ≠ 0 := fun h' =>
      hz (by simp [Fintype.prod_bool, h'])
    exact valueEqZero_653 h0 hf t (by simpa using hc)

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
