import P.TranscendenceValuations.ProjectiveEndomorphisms.Count
import P.TranscendenceValuations.ProjectiveEndomorphisms.TrivSqZeroExtProp
import P.TranscendenceValuations.CurveOrbitPoints.SequenceOfBlowups
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.IsRelPrimeEncardCondition
open MvPolynomial Filter ValuationHeightToolkit FunctionFieldHeights ProjectiveDynamics.CurveOrbitUltraproduct
noncomputable section

theorem arithmeticIdentity_7 {K F : Type} [Field K] [Field F] (f : K →+* F) (G : Finset (Germ filterInProof_6 K)) :
    ∀ᶠ n in filterInProof_6, ∃ z : Arithmetic.V.PointImpl (Germ filterInProof_6 K) F, ∀ g ∈ G, g ∈ z.A ∧ z.val g = f (residueEqZero g n) := by
  let ψ : MvPolynomial G ℤ →+* ℕ → K := eval₂Hom (Int.castRingHom _) fun g => residueEqZero g.1
  have x : ∀ g : G, ψ (X g) = residueEqZero g.1 := fun g => eval₂Hom_X' _ _ g
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian _ : (RingHom.ker ((idealIdentity K).comp ψ)).FG)
  filter_upwards [(eventually_all_finset s).2 fun P hP => Germ.coe_eq.1 (show (ψ P : Germ filterInProof_6 K) = ((0 : ℕ → K) : Germ filterInProof_6 K)
    from RingHom.mem_ker.1 (hs ▸ Submodule.subset_span hP : P ∈ RingHom.ker ((idealIdentity K).comp ψ)))] with n h
  have le : RingHom.ker ((idealIdentity K).comp ψ) ≤ RingHom.ker (f.comp ((Pi.evalRingHom _ n).comp ψ)) :=
    hs ▸ Submodule.span_le.2 fun P hP => (congrArg f (h P hP)).trans f.map_zero
  obtain ⟨z, hz⟩ := SectionsConesFramesSeparatesData.mvPolynomialIdentity_10 _ _ fun P h => le h
  refine ⟨z, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := hz g (X ⟨g, hg⟩) 1 (by rw [map_one]; exact one_ne_zero) (by
    rw [map_one, mul_one]; exact ((congrArg (idealIdentity K) (x ⟨g, hg⟩)).trans (germEqA g)).symm)
  exact ⟨h1, h2.trans (by rw [map_one, div_one]; exact congrArg (fun p : ℕ → K => f (p n)) (x ⟨g, hg⟩))⟩

theorem filterIdentity_26 {K L : Type} [Field K] [Field L] (f : K →+* L) :
    ∃ φ : Germ filterInProof_6 K →+* Germ filterInProof_6 L, ∀ a, ∀ᶠ n in filterInProof_6, residueEqZero (φ a) n = f (residueEqZero a n) :=
  ⟨{ toFun := Germ.map f
     map_one' := congrArg (idealIdentity L) (_root_.funext fun _ => f.map_one)
     map_zero' := congrArg (idealIdentity L) (_root_.funext fun _ => f.map_zero)
     map_mul' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (idealIdentity L) (_root_.funext fun _ => f.map_mul _ _)
     map_add' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (idealIdentity L) (_root_.funext fun _ => f.map_add _ _) },
    fun a => filterInProof_27 (f := fun n => f (residueEqZero a n)) (congrArg (Germ.map f) (germEqA a).symm)⟩

def detIsHomogeneous : addSubmonoidInProof AlgebraicClosureCarrier 1 →ₐ[AlgebraicClosureCarrier] Polynomial AlgebraicClosureCarrier := aeval ![1, Polynomial.X]

theorem evalIdentity_383 (G : addSubmonoidInProof AlgebraicClosureCarrier 1) (P : AlgebraicClosureCarrier) : (detIsHomogeneous G).eval P = eval ![1, P] G :=
  (aevalIdentity_129 _ P G).trans (congrArg (aeval · G) (_root_.funext fun i => by fin_cases i <;> simp))

theorem derivativeEqPderiv_2 (G : addSubmonoidInProof AlgebraicClosureCarrier 1) : (detIsHomogeneous G).derivative = detIsHomogeneous (pderiv 1 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [detIsHomogeneous]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    fin_cases i <;> simp [detIsHomogeneous] <;> ring

theorem chartImpl {t : Fin 2 → AlgebraicClosureCarrier} (h : t 0 ≠ 0) : t = t 0 • ![1, t 1 / t 0] := by
  funext i
  fin_cases i
  · simp
  · simp [mul_div_cancel₀ _ h]

theorem evalIdentity_227 {G : addSubmonoidInProof AlgebraicClosureCarrier 1} {e : ℕ} (h : G.IsHomogeneous e) {t : Fin 2 → AlgebraicClosureCarrier} (h0 : t 0 ≠ 0) :
    eval t G = t 0 ^ e * (detIsHomogeneous G).eval (t 1 / t 0) := by rw [evalIdentity_383, ← mvPolynomialIdentity_13 h, ← chartImpl h0]

theorem valueNeZero_460 {G : addSubmonoidInProof AlgebraicClosureCarrier 1} {e : ℕ} (h : G.IsHomogeneous e) (h0 : G ≠ 0) : detIsHomogeneous G ≠ 0 := fun c =>
  mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext fun t => by
    rw [map_mul, eval_X, map_zero]
    by_cases z : t 0 = 0
    · rw [z, zero_mul]
    · rw [evalIdentity_227 h z, c, Polynomial.eval_zero, mul_zero, mul_zero])

theorem evalIsHomogeneous {k : Type} [Field k] {f : Fin 2 → addSubmonoidInProof k 2} (h : ∀ i, SubfieldWittVectorCondition (f i)) :
    (evalInProof f).IsHomogeneous ((f 0).totalDegree - 1 + ((f 1).totalDegree - 1)) :=
  ((h 0).2.pderiv.mul (h 1).2.pderiv).sub (add_comm ((f 1).totalDegree - 1) _ ▸ (h 1).2.pderiv.mul (h 0).2.pderiv)

def Core (m : ℕ → ℕ) (ι : ℕ → Fin 3 → addSubmonoidInProof AlgebraicClosureCarrier 1) : Prop :=
  ∀ (B : Type) [Fintype B] (f : B → Fin 2 → addSubmonoidInProof Q 2), (∀ β i, SubfieldWittVectorCondition (f β i)) →
    ∀ᶠ n in filterInProof_6, ∃ S : Finset AlgebraicClosureCarrier, S.card ≤ 7 * m n ∧ ∀ P, ((detIsHomogeneous (ι n 0)).eval P ≠ 0 → ∃ β,
      eval (fun i => (detIsHomogeneous (ι n i)).eval P) (aevalIdentity_5 n (evalInProof (f β))) ≠ 0 ∧
        (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => detIsHomogeneous (ι n i)) (aevalIdentity_5 n (f β 0 * f β 1))) → P ∈ S

variable (aevalDistinct_2 : SpanAdjoinCondition) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → addSubmonoidInProof AlgebraicClosureCarrier 1} {q : ℕ → addSubmonoidInProof AlgebraicClosureCarrier 2}
  (hp : ∀ n, PrImpl (m n) (ι n) (q n)) (hm : Tendsto m filterInProof_6 atTop)
include aevalDistinct_2 hp hm

theorem nz {F : addSubmonoidInProof Q 2} (h : SubfieldWittVectorCondition F) : ∀ᶠ n in filterInProof_6, aeval (fun i => detIsHomogeneous (ι n i)) (aevalIdentity_5 n F) ≠ 0 := by
  filter_upwards [filterAevalIdentity h, aevalIdentityEqTotalDegree F, hm.eventually_gt_atTop F.totalDegree] with n h1 h2 h3
  rw [← comp_aeval]
  refine valueNeZero_460 (h1.2.aeval _ (hp n).hom.1) fun e => h3.not_ge ?_
  rw [← h2, ← (hp n).hom.2.totalDegree (hp n).prime.ne_zero]
  exact totalDegree_le_of_dvd_of_isDomain (((aevalDistinct_2 AlgebraicClosureCarrier _ _ _ (hp n)).1 _ h1).1 e) h1.1

end
end ProjectiveDynamics.IsRelPrimeEncardCondition
