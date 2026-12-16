import P.NumberFieldAbc.RelativeForm.MvPolynomial
import P.NumberFieldAbc.UniformEffectiveAlgebra.SupportCoeff

noncomputable section
namespace Arithmetic.RelativeForm.ModelInProof
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.One Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Fintype (card)
open Arithmetic.Variants.Toolkit.ChartSizes
variable {F : Type} [Field F]

namespace MatrixCondition_11

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} {c₀ : 𝓛.γ → F}
  {𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev MatrixConditionCarrier (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (s r' : ℕ) (Ξ : Type) : Type :=
  𝓛.γ ⊕ (ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def finrankEqLogHeight (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) {S : Type} (d : 𝓛.γ → S) (w : PrimeSubfieldCondition (σ ⊕ Fin r) s 𝓛.s r' S)
    (t : Ξ → S) :
    MatrixConditionCarrier 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (evalEqUniv w) t)

open Classical in
def mvPolynomialInProof_325 (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (evalEqUniv 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def mvPolynomialInProof_50 (𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : MatrixConditionCarrier 𝓛 s r' Ξ →
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (mvPolynomialInProof_325 𝒩 nm) (X ∘ .inr))

theorem matrixConditionEq {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCondition ι s s' r' S)
    (k : ArithmeticHyperbolicCarrier ι s s' r') :
    evalEqUniv (z.map f) k = f (evalEqUniv z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem boundedDegreeMvPolynomial_24 (k : ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    Bounded 1 (mvPolynomialInProof_325 𝒩 nm k) := by
  unfold mvPolynomialInProof_325
  cases evalEqUniv 𝒩.name k with
  | none => exact boundedDegreeMvPolynomial_3 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [boundedDegreeMvPolynomial _, boundedDegreeMvPolynomial_3 1]

theorem aevalEqName_2 (hn : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (mvPolynomialInProof_325 𝒩 nm k) =
        evalEqUniv (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [matrixConditionEq]
  unfold mvPolynomialInProof_325
  cases hk : evalEqUniv 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply,
        hφ.choose_spec]

theorem aevalIdentity_158 (hn : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (MatrixConditionCarrier 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (mvPolynomialInProof_50 𝒩 nm) H) =
      aeval (finrankEqLogHeight 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [mvPolynomialInProof_50, finrankEqLogHeight]
  · simp [mvPolynomialInProof_50, finrankEqLogHeight, aevalEqName_2 hn]
  · simp [mvPolynomialInProof_50, finrankEqLogHeight]

theorem addBound_62 (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ arithmeticVariants N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ arithmeticVariants N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ arithmeticVariants N g W D l' := by
  unfold arithmeticVariants arithmeticVariants_2
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (MatrixConditionCarrier 𝓛 s r' Ξ) ℤ} (hP : Bounded b P) (hQ : Bounded b Q)
    (hb : 2 * (b + 1) ≤ arithmeticVariants (card σ + r) g W D l')
    (h0 : aeval (finrankEqLogHeight 𝓛 c₀ (arithmeticRelativeForm 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (finrankEqLogHeight 𝓛 c₀ (arithmeticRelativeForm 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (finrankEqLogHeight 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (finrankEqLogHeight 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : Bounded (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ boundedDegree_6 hP (boundedDegree_5 hQ)
  have hS := aevalLeSupportCoeff hB (mvPolynomialInProof_50 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [boundedDegreeMvPolynomial _, boundedDegreeMvPolynomial_24 k, boundedDegreeMvPolynomial _]
  have := hI _ (boundedDegree (by rw [mul_one]; omega) hS) (by
    rw [aevalIdentity_158 h.named, h.names, map_sub, h0, sub_self])
  rw [aevalIdentity_158 h.named, map_sub] at this
  exact sub_eq_zero.mp this

def valueIdentity {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → MatrixConditionCarrier 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem aevalEqDerivation_2 {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : PrimeSubfieldCondition (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (finrankEqLogHeight 𝓛 d w t) (rename (valueIdentity j) P) = derivationInProof_2 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem evalIdentity_3 (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
        (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : Bounded 2 (if a = b then 1 else 0 : MvPolynomial (MatrixConditionCarrier 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using boundedDegreeMvPolynomial_4 (σ := MatrixConditionCarrier 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num),
                 boundedDegreeMvPolynomial_3 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (boundedDegree_3 (boundedDegreeMvPolynomial _) (boundedDegreeMvPolynomial _)) hC (addBound_62 g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [finrankEqLogHeight, evalEqUniv, arithmeticRelativeForm, h.point.dual, hab, this]
      · simp [finrankEqLogHeight, evalEqUniv, arithmeticRelativeForm, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [finrankEqLogHeight, evalEqUniv] using h1

theorem tangentImpl (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : Bounded g R) (col : κ → ArithmeticHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') (u : κ → F)
    (hu : ∑ l, derivationInProof_2 c₀ (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, evalEqUniv (arithmeticRelativeForm 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, derivationInProof_2 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * evalEqUniv (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : PrimeSubfieldCondition (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (finrankEqLogHeight 𝓛 d w t) (∑ l, rename (valueIdentity (s := s) (r' := r') (Ξ := Ξ) j)
          (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, derivationInProof_2 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * evalEqUniv w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aevalEqDerivation_2]
    rfl
  have hB := boundedDegreeMembership_2 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    boundedDegree_3 (boundedDegreeRename (boundedDegreeMvPolynomial_5 hR (.inr l))
        (valueIdentity (s := s) (r' := r') (Ξ := Ξ) j))
      (boundedDegree_3 (boundedDegreeMvPolynomial (.inr (.inl (.inl (j l))) : MatrixConditionCarrier 𝓛 s r' Ξ))
          (boundedDegreeMvPolynomial (.inr (.inl (col l)) : MatrixConditionCarrier 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (boundedDegreeMvPolynomial_3 _) (addBound_62 g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem isUnitGtElim (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (hvImpl : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (MatrixConditionCarrier 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : PrimeSubfieldCondition (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (finrankEqLogHeight 𝓛 d w t) M.det = (Matrix.of fun i j =>
          Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (boundedDegree (by omega) (boundedDegreeMvPolynomial _))
        (boundedDegree (by omega) (boundedDegreeCard M fun _ _ => boundedDegreeMvPolynomial _))
    (addBound_62 g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact hvImpl (nm p)

end MatrixCondition_11

theorem evalIdentityTangent : MatrixCondition_11 := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h hI hvImpl
  refine ⟨fun a b => MatrixCondition_11.evalIdentity_3 h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
      fun a i hi => ?_,
    MatrixCondition_11.isUnitGtElim h hI hvImpl⟩
  · exact MatrixCondition_11.tangentImpl h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact MatrixCondition_11.tangentImpl h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.cInProof a).1 i) fun _ => rfl
  · exact MatrixCondition_11.tangentImpl h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact MatrixCondition_11.tangentImpl h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.cInProof a).2 i hi) fun _ => rfl

end Arithmetic.RelativeForm.ModelInProof

end

noncomputable section
namespace Arithmetic.RelativeForm.ModelInProof
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Arithmetic.Variants.Toolkit.ChartSizes
variable {F : Type} [Field F]

private theorem boundedDegreeMvPolynomial_13 {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem renameIdentity_7 {σ γ γ' : Type} {r : ℕ} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r)) P) =
      rename Sum.inl (subst c P) := by
  simp only [subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem elimIdentity_35 {ι γ γ' : Type} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) = subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι F) =
      Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [subst, aeval_rename, h]

private theorem aevalIdentity_15 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = derivationInProof_2 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = derivationInProof_2 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [derivationInProof_2]
    · rintro (k | l) <;> simp [derivationInProof_2]
  exact RingHom.congr_fun h P

private theorem pderivEqZero_4 {σ ν : Type} (Q : MvPolynomial σ F) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem elimInl_2 : RelativeInequalityAtBoundedDegree := by
  intro σ γ' _ _ r g 𝓛 F _ c₀
    c' x V A hS hA
  classical
  have hF : ∀ l, subst (Sum.elim c₀ c') (mvPolynomialInProof_104 𝓛 γ' (.inl l)) =
      rename Sum.inl (subst c₀ (𝓛.R l)) :=
    fun l => renameIdentity_7 c₀ c' (𝓛.R l)
  have hG : ∀ i, subst (Sum.elim c₀ c') (mvPolynomialInProof_104 𝓛 γ' (.inr i)) = subst c₀ (𝓛.ρ i) :=
    fun i => elimIdentity_35 c₀ c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact boundedDegreeMvPolynomial_13 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact boundedDegreeMvPolynomial_13 (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, aevalIdentity_15]
      exact hA.zero i
  · intro v hvImpl hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact hvImpl _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, pderivEqZero_4] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have hdetImpl := hA.hAevalNeZero
      rw [matrixDependent, AlgHom.map_det] at hdetImpl
      by_contra hNeInProof
      refine hdetImpl (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hNeInProof, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end Arithmetic.RelativeForm.ModelInProof

end

noncomputable section
namespace Arithmetic.RelativeForm.ModelInProof
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.One
open Fintype (card)
open Arithmetic.Variants.Toolkit.ChartSizes
variable {F : Type} [Field F]

namespace MatrixConditionCondition_4

private theorem derivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : derivationInProof_2 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def zMod_8 {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem elimSym (hB : MvPolynomialBoundedDegreeCondition) (hIQ : NumDenCondition) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (m e : ℕ) (algebraMapInProof : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (hXIdentity_9 : q ∘ co = x)
    (hsym : ∀ f, Bounded e (num f) ∧ Bounded e (den f) ∧ derivationInProof_2 (Sum.elim algebraMapInProof c') x (den f) ≠ 0 ∧
      derivationInProof_2 (Sum.elim algebraMapInProof c') x (den f) * q (sym f) = derivationInProof_2 (Sum.elim algebraMapInProof c') x (num f))
    (hunit : ∀ f, IsUnit (derivationInProof_2 cS (v ∘ co) (den f)) ∧
      v (sym f) * derivationInProof_2 cS (v ∘ co) (den f) = derivationInProof_2 cS (v ∘ co) (num f))
    (cardInProof_136 : ∀ h, Bounded (2 * (m + 1) * (card Ψ * e + 1)) h → derivationInProof_2 (Sum.elim algebraMapInProof c') x h = 0 →
      derivationInProof_2 cS (v ∘ co) h = 0) :
    MvPolynomialBoundedDegreeCondition_3 m (Sum.elim algebraMapInProof (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB m e ((κ ⊕ γ') ⊕ ι) Ψ F S (Sum.elim (Sum.elim algebraMapInProof c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← derivationEqAeval, ← derivationEqAeval]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← derivationEqAeval, ← derivationEqAeval, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← derivationEqAeval] at h0 ⊢
      exact cardInProof_136 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim algebraMapInProof c') x) (q ∘ sym) ∘ zMod_8 =
      Sum.elim algebraMapInProof (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun hXIdentity_9 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ zMod_8 =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded m (rename (zMod_8 (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) m m h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem nameIdentity_2 (hB : MvPolynomialBoundedDegreeCondition) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} {c₀ : 𝓛.γ → F} {𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ}
    {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (elimSym_2 : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (hXIdentity_9 : q ∘ co = x)
    (cardInProof_136 : MvPolynomialBoundedDegreeCondition_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := arithmeticVariants (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, arithmeticVariants]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded a P →
      Bounded b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCondition.x elimSym_2.names) l
  have algebraMapInProof_162 : q (co l) = x l := congrFun hXIdentity_9 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact algebraMapInProof_162.trans hx.symm
    have := cardInProof_136 _ (mono _ 1 m (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := elimSym_2.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded m P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have haddImpl : Bounded 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 m hF haddImpl
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans algebraMapInProof_162.symm)
    have := cardInProof_136 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end MatrixConditionCondition_4

open MatrixConditionCondition_4 in
theorem numDen : MatrixConditionCondition_4 := by
  intro hB hIQ hE hC pderivInProof_11 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 F _ c₀
    𝒩 𝓜 I c' matrixMvPolynomial x V A ν q num den co sym hM
    hXIdentity_9 elimSym_2 hsym S _ c T Θ v hI hP hT hunit cardInProof_136
  have hElimSymIdentity := elimSym hB hIQ (arithmeticVariants (card σ + r) g W D l') e c₀ c' x
      (c ∘ matrixMvPolynomial) q v co sym num den
    hXIdentity_9 hsym hunit cardInProof_136
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (nameIdentity_2 hB elimSym_2 hXIdentity_9 hElimSymIdentity (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPolynomial ∘ Sum.inl) T v elimSym_2 hElimSymIdentity hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPolynomial ∘ Sum.inl) v elimSym_2 hElimSymIdentity hu,
    pderivInProof_11 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPolynomial ∘ Sum.inl) v elimSym_2 hElimSymIdentity hu⟩

end Arithmetic.RelativeForm.ModelInProof

end
