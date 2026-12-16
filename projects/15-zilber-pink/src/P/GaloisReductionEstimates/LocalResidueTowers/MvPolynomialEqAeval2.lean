module

public import P.ResidueGeometry.AdaptedBases.ExistsLift
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FixFlat

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory (FixCondition spanIdentity flatMem)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory.FixCondition
export _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory.FixCondition (map)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory.FixCondition
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (cardEqFintypeCardCardSubtype zModIsUnit iffCardSubmoduleIndep)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ}

namespace SupportSingleSubsetIsDenseTheory
open _root_.ArithmeticProofFramework.ResidueGeometry.SupportSingleSubsetIsDenseTheory

def mvPolynomialEqAeval (G : PrimePowerFiltrationRule W j) (c : Prop) [Decidable c] : PrimePowerFiltrationRule W (j + 1) :=
  fun L => if c then lowDigitExtension G L else G.up (j + 1) L

theorem spanIdentity_24 (G : PrimePowerFiltrationRule W j) (g : stableGLModPow p j) (s : Finset ℕ) (d : ℕ) :
    adaptedBoxSum G g s d = boxSum (Finset.range d) fun l => mvPolynomialEqAeval G (l ∈ s) (evenForm (column g l)) := rfl

theorem iteEqLeftIteEqRightEq (G : PrimePowerFiltrationRule W j) {c : Prop} [Decidable c] (hc : c) : mvPolynomialEqAeval G c = lowDigitExtension G :=
  funext fun _ => by simp [mvPolynomialEqAeval, hc]

theorem addIdentity_53 (G : PrimePowerFiltrationRule W j) {c : Prop} [Decidable c] (hc : ¬c) : mvPolynomialEqAeval G c = G.up (j + 1) :=
  funext fun _ => by simp [mvPolynomialEqAeval, hc]

theorem submoduleZModFinrankIdentity_3 (g : stableGLModPow p j) (l : ℕ) : IsUniformLocal (evenForm (column g l)) := submoduleZMod_15 (zModNeZero g l)

theorem linearIndependentZMod (g : stableGLModPow p j) (s : Finset ℕ) : MutuallyIndependent fun i : s => evenForm (column g i) :=
  (iffCardSubmoduleIndep.1 (submoduleZModGt g (Function.Embedding.subtype (· ∈ s)))).2

theorem univGt_3 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → MixedSampleSpace → Γ}
    (hE : IsUniformLocal fun ω α => E α ω) : MutuallyIndependent fun i : (Finset.univ : Finset σ) => E i := by
  obtain ⟨hloc, hpr⟩ := (iffCardSubmoduleIndep.1 hE).2
  refine ⟨fun i => hloc i, fun c => ?_⟩
  convert hpr fun α => c ⟨α, Finset.mem_univ α⟩ using 1
  · congr 1; funext ω
    exact propext ⟨fun hc α => hc ⟨α, Finset.mem_univ α⟩, fun hc i => hc i⟩
  · exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

theorem coordGt_2 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ]
    {E : σ → MixedSampleSpace → Γ} (hE : IsUniformLocal fun ω α => E α ω) {a b : σ} (hab : a ≠ b) :
    IsUniformLocal (pairVariables (E a) (E b)) :=
  hE.comp (cardEqFintypeCardCardSubtype ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom _ b))
    fun ⟨u, v⟩ => ⟨Function.update (fun _ => v) a u, by simp [Function.update_of_ne hab.symm]⟩)

theorem updateGt_2 {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → MixedSampleSpace → Γ}
    (hE : IsUniformLocal fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    IsUniformLocal fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  let F : (σ → Γ) → (σ → Γ) := fun v => Function.update v a (φ v)
  have hF : Function.Injective F := fun v w hvw => by
    have hNeInProof : ∀ i, i ≠ a → v i = w i := fun i hi => by
      simpa [F, Function.update_of_ne hi] using congrFun hvw i
    funext i
    by_cases hi : i = a
    · subst hi; exact hφ v w hNeInProof (by simpa [F] using congrFun hvw i)
    · exact hNeInProof i hi
  convert hE.comp (uniqueApplySymmApply (Equiv.ofBijective F (Finite.injective_iff_bijective.1 hF)))
    using 2 with ω
  funext α; by_cases hα : α = a <;> simp [F, hα]

private theorem boxIdentity_5 {Γ : Type} [Fintype Γ] [CommRing Γ] {x y : (MixedSampleSpace → Γ) → W.M.F} (hxy : Le x y)
    {L L' : MixedSampleSpace → Γ} (hL : IsUniformLocal (pairVariables L L')) (k : ℕ) :
    RadialMetricAction.box (x fun ω => L ω + k * L' ω) (y L') = RadialMetricAction.box (x L) (y L') := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : IsUniformLocal (pairVariables (fun ω => L ω + k * L' ω) L') := hL.comp (uniqueApplySymmApply
      (⟨fun v : Γ × Γ => (v.1 + k * v.2, v.2), fun v : Γ × Γ => (v.1 - k * v.2, v.2),
        fun v => by simp, fun v => by simp⟩ : Γ × Γ ≃ Γ × Γ))
    rw [← ih, ← hxy _ _ hu]
    congr 2; funext ω; push_cast; ring

theorem fromBlocksIdentity_3 {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) :
    linearForm q ι (∑ β, c β • a β) = natDegreeNeEval c fun β => linearForm q ι (a β) := by
  funext ω
  simp only [linearForm, natDegreeNeEval]
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [mul_assoc]

theorem updateRowEqUpdate {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R)
    (E : σ → MixedSampleSpace → R) (a : σ) (r : σ → R) :
    (fun α => natDegreeNeEval (M.updateRow a r α) E) = Function.update (fun α => natDegreeNeEval (M α) E) a (natDegreeNeEval r E) := by
  funext α; by_cases hα : α = a <;> simp [hα]

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : MixedSampleSpace → ZMod (p ^ (j + 1))}

include h hG

theorem exactsAddIdentity : IsCenteredEquivariant (mvPolynomialEqAeval G c) :=
  if hc : c then iteEqLeftIteEqRightEq G hc ▸ hG.eqvReflInd h else addIdentity_53 G hc ▸ (hG.matrixGtIndicatorBase h (Nat.le_succ j)).1

theorem valuationEqOne_23 (β : (ZMod (p ^ (j + 1)))ˣ) (hL : IsUniformLocal L) :
    mvPolynomialEqAeval G c (fun ω => β * L ω) = mvPolynomialEqAeval G c L :=
  if hc : c then iteEqLeftIteEqRightEq G hc ▸ hG.valuationEqOne_28 h β hL
  else addIdentity_53 G hc ▸ (hG.matrixGtIndicatorBase h (Nat.le_succ j)).2.2.2.1 β L hL

theorem iioLePow (hc : c → c') : Le (mvPolynomialEqAeval G c) (mvPolynomialEqAeval G c') := by
  by_cases h1 : c
  · rw [iteEqLeftIteEqRightEq G h1, iteEqLeftIteEqRightEq G (hc h1)]; exact hG.eqvReflEqv_2 h
  · rw [addIdentity_53 G h1]
    by_cases h2 : c'
    · rw [iteEqLeftIteEqRightEq G h2]; exact hG.le_lowDigitExtension
    · rw [addIdentity_53 G h2]; exact (hG.matrixGtIndicatorBase h (Nat.le_succ j)).2.1

theorem exactsAddIdentity_2 : Le (mvPolynomialEqAeval G c) (entropyFiltration W) :=
  if hc : c then iteEqLeftIteEqRightEq G hc ▸ hG.eqvReflEqv h else addIdentity_53 G hc ▸ (hG.matrixGtIndicatorBase h (Nat.le_succ j)).2.2.1

theorem addIdentity_287 (hL : IsUniformLocal (pairVariables L L')) :
    mvPolynomialEqAeval G c (fun ω => L ω + p * L' ω) ⊞₂ mvPolynomialEqAeval G c' L' = mvPolynomialEqAeval G c L ⊞₂ mvPolynomialEqAeval G c' L' := by
  by_cases hc : c
  · by_cases hd : c'
    · exact boxIdentity_5 (iioLePow h hG (fun _ => hd)) hL p
    · rw [iteEqLeftIteEqRightEq G hc, addIdentity_53 G hd]; exact hG.addIdentity_44 h hL
  · exact boxIdentity_5 (iioLePow h hG (fun e => absurd e hc)) hL p

theorem elimMemRange (hL : IsUniformLocal L) : IsPolarToInvariants (mvPolynomialEqAeval G c L) ∧ IsFixedByStabilizer L (mvPolynomialEqAeval G c L) :=
  ⟨(exactsAddIdentity h hG).isCentered L hL, fun g hg => by rw [(exactsAddIdentity h hG).eqv g L hL, hg]⟩

theorem spanIdentity_85 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal fun ω α => E α ω) {a b : σ} (hab : a ≠ b)
    (m : ZMod (p ^ (j + 1)))
    (e : mvPolynomialEqAeval G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ mvPolynomialEqAeval G (b ∈ s) (E b) =
      mvPolynomialEqAeval G (a ∈ s) (E a) ⊞₂ mvPolynomialEqAeval G (b ∈ s) (E b))
    {E' : σ → MixedSampleSpace → ZMod (p ^ (j + 1))}
    (hEImpl : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    IsUniformLocal (fun ω α => E' α ω) ∧
      boxSum Finset.univ (fun α => mvPolynomialEqAeval G (α ∈ s) (E' α)) =
        boxSum Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α) := by
  have hU : IsUniformLocal (fun ω α => E' α ω) := hEImpl ▸ updateGt_2 hE a (fun v => v a + m * v b)
    fun v w hNeInProof hvw => add_right_cancel (hNeInProof b hab.symm ▸ hvw)
  refine ⟨hU, ?_⟩
  have fl : ∀ {F : σ → MixedSampleSpace → _}, (IsUniformLocal fun ω α => F α ω) →
      FixCondition Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (F α) := fun hF =>
    flatMem (univGt_3 hF) fun i _ => elimMemRange h hG ((iffCardSubmoduleIndep.1 hF).1 i)
  rw [(fl hU).spanIdentity_39 (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (fl hE).spanIdentity_39 (Finset.mem_univ a) (Finset.mem_univ b) hab]
  subst hEImpl
  simp only [Function.update_self, Function.update_of_ne hab.symm]
  rw [e]; congr 1
  exact spanIdentity fun i hi => by simp at hi; simp [Function.update_of_ne hi.2]

theorem spanIdentity_98 {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, digitAt p 0 (M a b) = 0) :
    boxSum Finset.univ (fun α => mvPolynomialEqAeval G (α ∈ s) (natDegreeNeEval (M α) E)) =
      boxSum Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α) := by
  have addEqBox : ∀ a b, natDegreeNeEval (a + b) E = fun ω => natDegreeNeEval a E ω + natDegreeNeEval b E ω :=
    fun a b => funext fun ω => by simp [natDegreeNeEval, add_mul, Finset.sum_add_distrib]
  have smulApplyAddApplyEq : ∀ t (a : σ → _), natDegreeNeEval (t • a) E = fun ω => t * natDegreeNeEval a E ω :=
    fun t a => funext fun ω => by simp [natDegreeNeEval, Finset.mul_sum, mul_assoc]
  have pre : ∀ (g : Matrix σ σ _) l r (φ : (σ → _) → _)
      (hφ : ∀ v w, (∀ i ≠ l, v i = w i) → φ v = φ w → v l = w l)
      (hw : ∀ ω, φ (fun β => natDegreeNeEval (g.updateRow l r β) E ω) = natDegreeNeEval (g l) E ω),
      (IsUniformLocal fun ω α => natDegreeNeEval (g.updateRow l r α) E ω) → IsUniformLocal fun ω α => natDegreeNeEval (g α) E ω := by
    intro g l r φ hφ hw hn
    convert updateGt_2 hn l φ hφ using 2 with ω
    funext α; by_cases hα : α = l <;> simp [hα, hw, Matrix.updateRow_ne]
  have extInProof_24 : IsUniformLocal fun ω α => natDegreeNeEval (M α) E ω := by
    convert hE.comp (uniqueApplySymmApply (Matrix.toLinearEquiv' M hM.invertible).toEquiv) using 1
    rfl
  refine zModIsUnit s (fun g => (IsUniformLocal fun ω α => natDegreeNeEval (g α) E ω) →
      boxSum Finset.univ (fun α => mvPolynomialEqAeval G (α ∈ s) (natDegreeNeEval (g α) E)) =
        boxSum Finset.univ fun α => mvPolynomialEqAeval G (α ∈ s) (E α))
    (fun _ => spanIdentity fun α _ => by
      rw [show natDegreeNeEval ((1 : Matrix σ σ _) α) E = E α from
        funext fun ω => by simp [natDegreeNeEval, Matrix.one_apply]])
    ?_ ?_ ?_ M hM hs extInProof_24
  · intro g l β ih hn
    have hp : IsUniformLocal fun ω α => natDegreeNeEval (g α) E ω :=
      pre g l _ (fun v => ↑β⁻¹ * v l)
        (fun v w _ hvw => (Units.mul_right_inj β⁻¹).1 hvw) (fun ω => by simp [smulApplyAddApplyEq]) hn
    rw [← ih hp]
    refine spanIdentity fun α _ => ?_
    by_cases hα : α = l
    · subst hα; rw [Matrix.updateRow_self, smulApplyAddApplyEq]; exact valuationEqOne_23 h hG β ((iffCardSubmoduleIndep.1 hp).1 α)
    · rw [Matrix.updateRow_ne hα]
  · intro g l l' hll' hAevalIdentity_7 ih hn
    have hp : IsUniformLocal fun ω α => natDegreeNeEval (g α) E ω :=
      pre g l _ (fun v => v l - v l') (fun v w hvImpl hvw => sub_left_inj.1 (hvImpl l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, addEqBox]) hn
    rw [← ih hp]
    refine (spanIdentity_85 h hG s hp hll' 1 ?_ ?_).2
    · have hle := iioLePow h hG (G := G) (c := l ∈ s) (c' := l' ∈ s) (by tauto)
      simpa using hle _ _ (coordGt_2 hp hll')
    · funext α; by_cases hα : α = l <;> simp [hα, addEqBox, Matrix.updateRow_ne]
  · intro g l l' hll' ih hn
    have hp : IsUniformLocal fun ω α => natDegreeNeEval (g α) E ω :=
      pre g l _ (fun v => v l - p * v l')
        (fun v w hvImpl hvw => sub_left_inj.1 (hvImpl l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, addEqBox, smulApplyAddApplyEq]) hn
    rw [← ih hp]
    refine (spanIdentity_85 h hG s hp hll' p (addIdentity_287 h hG (coordGt_2 hp hll')) ?_).2
    funext α; by_cases hα : α = l <;> simp [hα, addEqBox, smulApplyAddApplyEq, Matrix.updateRow_ne]

theorem submoduleZModGt_2 (g : stableGLModPow p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    FixCondition s fun l => mvPolynomialEqAeval G (c l) (evenForm (column g l)) :=
  flatMem (linearIndependentZMod g s) fun i _ => elimMemRange h hG (submoduleZModFinrankIdentity_3 g i)

theorem spanIdentity_84 (g : stableGLModPow p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    adaptedBoxSum G g s d = boxSum Finset.univ fun α : Fin d => mvPolynomialEqAeval G ((π α : ℕ) ∈ s) (evenForm (column g (π α))) := by
  have hfl : FixCondition Finset.univ fun α : Fin d => mvPolynomialEqAeval G ((α : ℕ) ∈ s) (evenForm (column g α)) :=
    flatMem (univGt_3 (submoduleZModGt g Fin.valEmbedding)) fun i _ => elimMemRange h hG (submoduleZModFinrankIdentity_3 g i)
  have hr : Finset.range d = (Finset.univ : Finset (Fin d)).map Fin.valEmbedding := by ext; simp
  rw [spanIdentity_24, hr, FixCondition.map _ (submoduleZModGt_2 h hG g _ (· ∈ s))]
  have e := FixCondition.map (s := Finset.univ)
    (u := fun α : Fin d => mvPolynomialEqAeval G ((α : ℕ) ∈ s) (evenForm (column g α)))
    π.toEmbedding (by rw [Finset.map_univ_equiv]; exact hfl)
  rwa [Finset.map_univ_equiv] at e

theorem rowHaEq {g g' : stableGLModPow p j} {s s' : Finset ℕ} {d : ℕ} {BsImpl : Submodule (ZMod p) (FpSpace p)}
    (ha : IsAdaptedBasis g s d BsImpl) (ha' : IsAdaptedBasis g' s' d BsImpl) : adaptedBoxSum G g' s' d = adaptedBoxSum G g s d := by
  obtain ⟨π, M, hM, hπ, hb, hfr⟩ := isUnitEqFinsupp ha ha'
  have hU := submoduleZModGt g (Fin.valEmbedding (n := d))
  rw [spanIdentity_84 h hG g' s' π, spanIdentity_84 h hG g s (Equiv.refl _)]
  have key := spanIdentity_98 h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) hU hM
    (fun a ha b hb' => hb a b (Finset.mem_filter.1 ha).2
      fun h' => hb' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
  refine (spanIdentity fun α _ => ?_).trans (key.trans (spanIdentity fun α _ => ?_))
  · rw [hfr α]; simp only [evenForm, fromBlocksIdentity_3]; simp [mvPolynomialEqAeval, hπ α]
  · simp [mvPolynomialEqAeval]; congr

end SupportSingleSubsetIsDenseTheory

open SupportSingleSubsetIsDenseTheory

variable [W.IsDense] {D : PrimeDigitModel W} {η l : ℝ} (h : IsAdmissibleWindow p η l) {G : PrimePowerFiltrationRule W j} (hG : IsGoodRule D η l j G)
  {BsImpl finrankZModSubmodule : Submodule (ZMod p) (FpSpace p)} {d : ℕ}

include h hG

theorem onePointIdentity_3 {g : stableGLModPow p j} {s} (ha : IsAdaptedBasis g s d BsImpl) : subspaceFiltration G BsImpl d = adaptedBoxSum G g s d := by
  rw [subspaceFiltration, dite_cond_eq_true (eq_true ⟨(g, s), ha⟩)]
  exact SupportSingleSubsetIsDenseTheory.rowHaEq h hG ha
    (Exists.choose_spec (p := fun valuationLtIsAlgebraic : stableGLModPow p j × Finset ℕ => IsAdaptedBasis valuationLtIsAlgebraic.1 valuationLtIsAlgebraic.2 d BsImpl) ⟨(g, s), ha⟩)

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
