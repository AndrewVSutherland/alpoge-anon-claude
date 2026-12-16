import P.EffectiveFunctionFields.SpecialisationHeights.ValuationConditionCondition
import P.EffectiveFunctionFields.SpecialisationHeights.Height
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

noncomputable section

namespace Arithmetic.MilnorWood.Cone.WeightsNatAbsDvdNatAbsTheory
open MvPolynomial Arithmetic.V.EffectiveForm

variable {n : ℕ}

private abbrev indepInProof_4 (X : submoduleInProof_4 n) : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin n, X.τ, X.basis.1⟩

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P := (boundedDegree_2 σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  have := (boundedDegree_2 σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

private theorem boundedDegreeMvPolynomial {σ : Type} (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem boundedDegreeMvPolynomial_3 {σ : Type} (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.1

private theorem boundedDegree_3 {σ : Type} {g g' : ℕ} {P R : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hR : Bounded g' R) : Bounded (g + g') (P * R) :=
  (boundedDegree_2 σ σ g g' P R).2.2.2.2.2.2.1 hP hR

private theorem boundedDegree_4 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) :
    Bounded (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem boundedDegreeMvPolynomial_8 {σ : Type} (i : σ) (k : ℕ) : Bounded k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using boundedDegree_4 (boundedDegreeMvPolynomial i) k

private theorem aevalLeSupportCoeff {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded g' (f i)) : Bounded (g + g * g') (aeval f P) :=
  (boundedDegree_2 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem algOfSize {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hB, hz⟩

private theorem algOfSizeAeval {G : ℕ → ℕ} (modelCondition_11 : SizeCalculus.ModelCondition G) {X : submoduleInProof_4 n} {ι : Type} {g : ℕ}
    (w : ι → X.K) (hw : ∀ l, AlgOfSize g X.τ (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded g P) :
    AlgOfSize (G g) X.τ (aeval w P) :=
  (modelCondition_11.2.1 (indepInProof_4 X) g ι).1 w (aeval w P) hw ⟨P, 1, hP, boundedDegreeMvPolynomial_2 g, by simp, by rw [map_one]; exact one_mul (aeval w P : X.K)⟩

private theorem algOfSize_7 {G : ℕ → ℕ} (modelCondition_11 : SizeCalculus.ModelCondition G) {X : submoduleInProof_4 n} {g : ℕ} {a : X.K}
    (ha : AlgOfSize g X.τ a) : AlgOfSize (G g) X.τ a⁻¹ :=
  (modelCondition_11.1 (indepInProof_4 X) g a a ha ha).2.2.2.1

private theorem powEqENNReal (Q : System) {K : Type} [Field K] (x : Fin Q.N → K) (p : Fin Q.N) :
    Q.pow x p = aeval x (if 0 < Q.wt p then (X p ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Fin Q.N) ℤ) else 0) := by
  unfold System.pow; split_ifs <;> simp

theorem algOfSizeEmptyElim_2 {G : ℕ → ℕ} (modelCondition_11 : SizeCalculus.ModelCondition G) {Q : System} {X : submoduleInProof_4 n}
    {x : Fin Q.N → X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, AlgOfSize s X.τ (x p)) (p : Fin Q.N) :
    AlgOfSize (G s) X.τ (Q.pow x p) := by
  rw [powEqENNReal]
  refine algOfSizeAeval modelCondition_11 x hx ?_
  split_ifs
  · exact boundedDegree ((Nat.div_le_self _ _).trans hW) (boundedDegreeMvPolynomial_8 p _)
  · exact boundedDegreeMvPolynomial_3 s

theorem algOfSize_27 {G : ℕ → ℕ} (modelCondition_11 : SizeCalculus.ModelCondition G) {Q : System} {X : submoduleInProof_4 n}
    {x : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, AlgOfSize s X.τ (x p))
    (ha : AlgOfSize s X.τ a) (p : Fin Q.N) (e : ℕ) :
    AlgOfSize (G (s + Q.W + e)) X.τ (Q.pow x p * a ^ e) := by
  let w : Option (Fin Q.N) → X.K := fun o => o.elim a x
  have hw : ∀ l, AlgOfSize (s + Q.W + e) X.τ (w l) := by
    rintro (_ | q)
    · exact algOfSize (by omega) ha
    · exact algOfSize (by omega) (hx q)
  have key : Q.pow x p * a ^ e = aeval w ((if 0 < Q.wt p then
      (MvPolynomial.X (some p) ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Option (Fin Q.N)) ℤ) else 0) *
      MvPolynomial.X none ^ e) := by
    unfold System.pow; split_ifs <;> simp [w]
  rw [key]
  refine algOfSizeAeval modelCondition_11 w hw (boundedDegree ?_ (boundedDegree_3 (g := Q.W) ?_ (boundedDegreeMvPolynomial_8 none e)))
  · omega
  · split_ifs
    · exact boundedDegree (Nat.div_le_self _ _) (boundedDegreeMvPolynomial_8 _ _)
    · exact boundedDegreeMvPolynomial_3 _

private theorem natAbsBound_24 {Q : System} (hL : Q.ModelCondition) (p : Fin Q.N) : (Q.wt p).natAbs ≤ Q.W := by
  by_cases h : Q.wt p = 0
  · simp [h]
  · have hd := hL.weights.2.1 p h
    exact Nat.le_of_dvd hL.weights.1 (Int.natAbs_dvd_natAbs.2 hd |>.trans (by simp))

private def mvPolynomialInProof_900 (Q : System) (p : Fin Q.N) : MvPolynomial (Fin Q.N ⊕ Bool) ℤ :=
  MvPolynomial.X (Sum.inl p) * if 0 ≤ Q.wt p then MvPolynomial.X (Sum.inr false) ^ (Q.wt p).toNat
    else MvPolynomial.X (Sum.inr true) ^ (-Q.wt p).toNat

private theorem aevalEqEvalIff (Q : System) {K : Type} [Field K] (z : Fin Q.N → K) (a : K) (p : Fin Q.N) :
    aeval (Sum.elim z fun b => if b then a else a⁻¹) (mvPolynomialInProof_900 Q p) = Q.evalIff a⁻¹ z p := by
  unfold mvPolynomialInProof_900 System.evalIff
  split_ifs with h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    simp [hk, mul_comm]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -Q.wt p by omega)
    have hw : Q.wt p = -(k : ℤ) := by omega
    simp [hw, mul_comm]

private theorem boundedDegreeMvPolynomial_77 {Q : System} (hL : Q.ModelCondition) {s : ℕ} (hW : Q.W ≤ s) (p : Fin Q.N) :
    Bounded (1 + s) (mvPolynomialInProof_900 Q p) := by
  have hp := natAbsBound_24 hL p
  unfold mvPolynomialInProof_900
  refine boundedDegree_3 (boundedDegreeMvPolynomial _) ?_
  split_ifs
  · exact boundedDegree (by omega) (boundedDegreeMvPolynomial_8 _ _)
  · exact boundedDegree (by omega) (boundedDegreeMvPolynomial_8 _ _)

theorem algOfSizeEvalIff {G : ℕ → ℕ} (hG : ValuationCondition G) (modelCondition_11 : SizeCalculus.ModelCondition G) {Q : System} {X : submoduleInProof_4 n}
    {z : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hL : Q.ModelCondition) (hQ : Q.CardNatAbsCondition s) (hz : ∀ p, AlgOfSize s X.τ (z p))
    (ha : AlgOfSize s X.τ a) :
    (∀ p, AlgOfSize (G^[4] s) X.τ (Q.evalIff a⁻¹ z p)) ∧
      ∀ S l, AlgOfSize (G^[4] s) X.τ (aeval (Q.evalIff a⁻¹ z) (Q.δ S l))⁻¹ := by
  have hself : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)
  have hsG : s + 2 ≤ G s := hself s
  have hW : Q.W ≤ s := by have := hQ.1; omega
  let w : Fin Q.N ⊕ Bool → X.K := Sum.elim z fun b => if b then a else a⁻¹
  have hw : ∀ l, AlgOfSize (G s) X.τ (w l) := by
    rintro (q | _ | _)
    · exact algOfSize (by omega) (hz q)
    · exact algOfSize_7 modelCondition_11 ha
    · exact algOfSize (by omega) ha
  have hupImpl : ∀ b, b ≤ G b := fun b => by have := hself b; omega
  have ltTransPolynomialIdentityLt : G^[3] s ≤ G^[4] s := by
    rw [Function.iterate_succ_apply']; exact hupImpl _
  have zModCastHom_3 : G^[2] s ≤ G^[4] s := by
    refine le_trans ?_ ltTransPolynomialIdentityLt; rw [Function.iterate_succ_apply' G 2]; exact hupImpl _
  have evalEqNatDegree : ∀ p, AlgOfSize (G^[2] s) X.τ (Q.evalIff a⁻¹ z p) := fun p => by
    rw [← aevalEqEvalIff]
    exact algOfSizeAeval modelCondition_11 w hw (boundedDegree (by omega) (boundedDegreeMvPolynomial_77 hL hW p))
  refine ⟨fun p => algOfSize zModCastHom_3 (evalEqNatDegree p), fun S l => ?_⟩
  have hB : Bounded (s + s * (1 + s)) (aeval (mvPolynomialInProof_900 Q) (Q.δ S l)) :=
    aevalLeSupportCoeff ((hQ.2 l).2 S).2 _ (boundedDegreeMvPolynomial_77 hL hW)
  have hle : s + s * (1 + s) ≤ G s := by
    have h1 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 s
    nlinarith
  have hvalImpl : aeval (Q.evalIff a⁻¹ z) (Q.δ S l) = aeval w (aeval (mvPolynomialInProof_900 Q) (Q.δ S l)) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [show (fun i => aeval w (mvPolynomialInProof_900 Q i)) = Q.evalIff a⁻¹ z from funext (aevalEqEvalIff Q z a)]
  rw [hvalImpl]
  exact algOfSize ltTransPolynomialIdentityLt (algOfSize_7 modelCondition_11 (algOfSizeAeval modelCondition_11 w hw (boundedDegree hle hB)))

end Arithmetic.MilnorWood.Cone.WeightsNatAbsDvdNatAbsTheory
