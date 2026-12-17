import P.NumberFieldAbc.RelativeForm.MvPolynomial

noncomputable section
namespace Arithmetic.RelativeForm.ModelInProof
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)
open Arithmetic.Variants.Toolkit.ChartSizes
variable {F : Type} [Field F]

namespace MatrixCondition_10

theorem boundedDegree (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P := (hB ι ι g g' P P).1 h hP

theorem boundedDegreeMvPolynomial (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} (i : ι) : Bounded 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_3 (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} (g : ℕ) : Bounded g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1

theorem boundedDegreeMvPolynomial_2 (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} (g : ℕ) : Bounded g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem boundedDegree_5 (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded g P) :
    Bounded g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP

theorem boundedDegree_6 (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ}
    (hP : Bounded g P)
    (hQ : Bounded g Q) : Bounded (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem boundedDegreeMvPolynomial_5 (hB : MvPolynomialBoundedDegreeCondition) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded g P) (i : ι) : Bounded (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem boundedDegreeRename (hB : MvPolynomialBoundedDegreeCondition) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : Bounded g P) : Bounded g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem boundedDegreeCard (hB : MvPolynomialBoundedDegreeCondition) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, Bounded g (M i j)) :
    Bounded (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem boundedDegreeSumAlgEquiv_2 (hB : MvPolynomialBoundedDegreeCondition) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ)
    (hR : Bounded g R)
    (a : ι →₀ ℕ) : Bounded g ((sumAlgEquiv ℤ ι τ R).coeff a) :=
        (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a

theorem addBound_62 {N g W D l' : ℕ} : g ≤ arithmeticVariants N g W D l' := by
  unfold arithmeticVariants arithmeticVariants_2
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem addBound_185 {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤
    arithmeticVariants N g W D l' := by
  unfold arithmeticVariants arithmeticVariants_2
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem derivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c y P = aeval (Sum.elim c y) P := by
  simp [derivationInProof_2, aeval_def, algebraMap_int_eq]

theorem aevalElim_3 {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        derivationInProof_2 a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, derivationEqAeval, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : MvPolynomialBoundedDegreeCondition) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : MvPolynomialBoundedDegreeCondition_3 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded G P) (h0 : derivationInProof_2 c₀ (q ∘ pt) P = 0) :
    derivationInProof_2 c (v ∘ pt) P = 0 := by
  rw [← aevalElim_3]
  exact hI _ (boundedDegreeRename hB _ hP) (by rw [aevalElim_3]; exact h0)

theorem derivationIdentity_19 {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : MvPolynomialBoundedDegreeCondition) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : MvPolynomialBoundedDegreeCondition_3 G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded B P) (hbasisApply : B + 2 ≤ G) (p : Ξ)
    (hp : q p = derivationInProof_2 c₀ (q ∘ pt) P) : derivationInProof_2 c (v ∘ pt) P = v p := by
  have hb : Bounded (B + 1) (rename (Sum.map id pt) P) :=
    boundedDegreeRename hB _ (boundedDegree hB (by omega) hP)
  have hX : Bounded (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    boundedDegree_5 hB (boundedDegree hB (by omega) (boundedDegreeMvPolynomial hB _))
  have h := hI _ (boundedDegree hB hbasisApply (boundedDegree_6 hB hb hX)) (by
    rw [map_add, map_neg, aevalElim_3, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, aevalElim_3, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem aevalIdentity_76 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem coeffEqAeval_2 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap P)).coeff m) := by
  rw [aevalIdentity_76, coeff_map]
  rfl

theorem mvPolynomialIdentity_31 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (subst c P) = derivationInProof_2 c y P := by
  rw [derivationEqAeval]
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem pderivEqAeval_2 {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (subst c P) = subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem evalEqDerivation_4 {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (matrixDependent fun i => subst c (ρ i)) =
      derivationInProof_2 c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (matrixDependent fun i => subst c (ρ i)) =
      subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [matrixDependent, show subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) :
          MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact pderivEqAeval_2 c (Sum.inr j) (ρ i)
  rw [h, mvPolynomialIdentity_31]

theorem derivationEqMatrix {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ]
    (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    derivationInProof_2 c y (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
        (R i)).det =
      (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else derivationInProof_2 c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem nameIdentity {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} {c₀ : 𝓛.γ → F}
    {𝒩 : NameSpanChartKindData σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F}
    {nm : Ξ → Φ}
    (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
        some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCondition.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩

end MatrixCondition_10

open MatrixCondition_10 in
theorem nameIdentityName : MatrixCondition_10 := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c T v h hI hvImpl hT z
  classical
  choose pt hptImpl using nameIdentity h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCondition.x h.names) l
    rw [hptImpl l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [hptImpl l]
    rfl
  have hG : g ≤ arithmeticVariants (card σ + r) g W D l' := addBound_62
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact hvImpl _
  · rw [hz]
    exact transfer hB hI pt _ (boundedDegree hB hG (h.size.2.2 i))
        (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := coeffEqAeval_2 c₀ (𝓛.ρ i) m
    have e₁ := coeffEqAeval_2 c (𝓛.ρ i) m
    have h0 : aeval c₀ ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff m) = 0 := by
      rw [← e₀]
      by_contra hNeInProof
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 hNeInProof)) (h.degree i))
    have hQ := boundedDegreeSumAlgEquiv_2 hB _ (boundedDegreeRename hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (boundedDegree hB hG (boundedDegreeRename hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have hJImpl := boundedDegreeCard hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => boundedDegreeMvPolynomial_5 hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at hJImpl
    rw [evalEqDerivation_4, hz, derivationIdentity_19 hB hI pt _ hJImpl (addBound_185 (by omega)) p
      (by rw [← hx, ← evalEqDerivation_4, ← coe_aeval_eq_eval]; exact hp)]
    exact hvImpl _
  · have h0 : eval (x ∘ Sum.inl) (subst c₀ (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Algebra.algebraMap_self] at h0
      exact h0
    rw [mvPolynomialIdentity_31, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (boundedDegree hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := boundedDegreeCard hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact boundedDegreeMvPolynomial_2 hB _
        · exact boundedDegreeMvPolynomial_3 hB _
        · exact boundedDegreeMvPolynomial_5 hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := derivationIdentity_19 hB hI (pt ∘ Sum.inl) _ hE (addBound_185 (by omega)) p
      (by rw [derivationEqMatrix]; exact hp)
    rw [hz, ← derivationEqMatrix]
    exact (congrArg IsUnit e).mpr (hvImpl (nm p))

end Arithmetic.RelativeForm.ModelInProof

end

noncomputable section
namespace Arithmetic.RelativeForm.ModelInProof
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition (subst)
open Fintype (card)
open Arithmetic.Variants.Toolkit.ChartSizes
variable {F : Type} [Field F]

namespace ArithmeticVariantsCondition

theorem derivationEqAeval {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationInProof_2 c x P = aeval (Sum.elim c x) P := by
  rw [derivationInProof_2, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aevalIdentity_15 {γ ι : Type} (c : γ → F) (x : ι → F) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem pderivEqAeval_2 {γ ι : Type} (c : γ → F) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem aevalIdentity_44 {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l) q) := by
  rw [pderivEqAeval_2, aevalIdentity_15]

theorem quotOfSize (hB : MvPolynomialBoundedDegreeCondition) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → F} {y : F}
    (hy : QuotOfSize g w y) : QuotOfSize g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem boundedDegreeMvPolynomial_3 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem boundedDegreeMvPolynomial_5 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded g P) (i : τ) :
    Bounded (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem boundedDegreeRename (hB : MvPolynomialBoundedDegreeCondition) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : Bounded g P)
    (f : τ → τ') : Bounded g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem boundedDegreeMvPolynomial_17 (hB : MvPolynomialBoundedDegreeCondition) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    Bounded g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact boundedDegreeMvPolynomial_3 hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) {c₀ : 𝓛.γ → F}

def matrixMvPolynomial_16 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvPolynomialInProof_341 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def matrixMvPolynomial_15 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvPolynomialInProof_366 (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem uEqZero_2 {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim c₀ x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) F :=
    Matrix.of fun i m => aeval (Sum.elim c₀ x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with hJImpl
  have hdetImpl : J.det ≠ 0 := by
    have h := isIntegralInProof_181.hAevalNeZero
    rw [matrixDependent, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [hJImpl, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [aevalIdentity_44]
  have hvImpl : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, hJImpl, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdetImpl hvImpl
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → F} {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}

omit [Fintype σ] in
theorem boundedDegree_41 (hB : MvPolynomialBoundedDegreeCondition) {g : ℕ} (hS : 𝓛.CardNatAbsCondition g) (a l : σ ⊕ Fin r) :
    Bounded (2 * g) (matrixMvPolynomial_16 𝓛 a l) := by
  rcases a with j | i
  · simp only [matrixMvPolynomial_16, Matrix.of_apply, Sum.elim_inl]
    exact boundedDegreeMvPolynomial_17 hB _ _
  · exact boundedDegreeMvPolynomial_5 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem boundedDegreeMvPolynomial_27 (hB : MvPolynomialBoundedDegreeCondition) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    Bounded (2 * g) (mvPolynomialInProof_341 𝓛 i a) := by
  rcases a with j | i'
  · exact boundedDegreeMvPolynomial_17 hB _ _
  · exact boundedDegreeMvPolynomial_3 hB _

omit [Fintype σ] in
theorem boundedDegree_37 (hB : MvPolynomialBoundedDegreeCondition) {g : ℕ} (hS : 𝓛.CardNatAbsCondition g) (a l : σ ⊕ Fin r) :
    Bounded (2 * g) (matrixMvPolynomial_15 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact boundedDegreeMvPolynomial_17 hB _ _
    · simp only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact boundedDegreeRename hB (boundedDegreeMvPolynomial_5 hB (hS.2.1 j) (.inr l')) _
      · exact boundedDegreeMvPolynomial_3 hB _
  · exact boundedDegreeMvPolynomial_5 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem boundedDegreeMvPolynomial_30 (hB : MvPolynomialBoundedDegreeCondition) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    Bounded (2 * g) (mvPolynomialInProof_366 𝓛 k a) := by
  rcases a with j | i'
  · exact boundedDegreeMvPolynomial_17 hB _ _
  · exact boundedDegreeMvPolynomial_3 hB _

theorem aevalIdentity_133 (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c₀ x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (matrixMvPolynomial_16 𝓛 a l) * V i l = aeval (Sum.elim c₀ x) (mvPolynomialInProof_341 𝓛 i a) := by
  rcases a with j | i'
  · simp [matrixMvPolynomial_16, mvPolynomialInProof_341, apply_ite, isIntegralInProof_181.dual i j]
  · simpa [matrixMvPolynomial_16, mvPolynomialInProof_341, derivationEqAeval] using isIntegralInProof_181.tangent i i'

theorem uEqZero_4 (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (matrixMvPolynomial_16 𝓛 a l) * u l = 0) : u = 0 := by
  refine uEqZero_2 𝓛 isIntegralInProof_181 u (fun j => ?_) (fun i => ?_)
  · simpa [matrixMvPolynomial_16, apply_ite] using hu (.inl j)
  · simpa only [matrixMvPolynomial_16, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem aevalIdentity_126 (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c₀ x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim c₀ x) (matrixMvPolynomial_15 𝓛 a l) * A k l = aeval (Sum.elim c₀ x) (mvPolynomialInProof_366 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [matrixMvPolynomial_15, mvPolynomialInProof_366, apply_ite, isIntegralInProof_181.existsSubmoduleSpan k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have hNeInProof : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (isIntegralInProof_181.cInProof k).2 j hj
      simp only [derivationEqAeval] at h
      simp only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [mvPolynomialInProof_366, hNeInProof, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [matrixMvPolynomial_15, mvPolynomialInProof_366, derivationEqAeval] using (isIntegralInProof_181.cInProof k).1 i'

theorem uEqZero_5 (isIntegralInProof_181 : EtalePointTangentFrames 𝓛 c₀ x V A) (u : σ ⊕ Fin r → F)
    (hu : ∀ a, ∑ l, aeval (Sum.elim c₀ x) (matrixMvPolynomial_15 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine isIntegralInProof_181.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
          Sum.elim_inr,
        Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, aeval_rename,
            Sum.elim_comp_map] at h
      simp only [aevalIdentity_44, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact uEqZero_2 𝓛 isIntegralInProof_181 u (fun j => congrFun hσ j)
    (fun i => by simpa only [matrixMvPolynomial_15, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end ArithmeticVariantsCondition

open ArithmeticVariantsCondition in
theorem hsizeCard : ArithmeticVariantsCondition := by
  intro hB hC σ _ _ r g 𝓛 F _ c₀
    x V A hS isIntegralInProof_181 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      arithmeticVariants_2 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, arithmeticVariants_2]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact quotOfSize hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (matrixMvPolynomial_16 𝓛)
        (mvPolynomialInProof_341 𝓛 i)
      (V i) (boundedDegree_41 hB hS) (boundedDegreeMvPolynomial_27 hB g i) (uEqZero_4 isIntegralInProof_181)
          (aevalIdentity_133 isIntegralInProof_181 i) l)
  · exact quotOfSize hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ F (Sum.elim c₀ x) (matrixMvPolynomial_15 𝓛)
        (mvPolynomialInProof_366 𝓛 k)
      (A k) (boundedDegree_37 hB hS) (boundedDegreeMvPolynomial_30 hB g k) (uEqZero_5 isIntegralInProof_181)
          (aevalIdentity_126 isIntegralInProof_181 k) l)

end Arithmetic.RelativeForm.ModelInProof

end
