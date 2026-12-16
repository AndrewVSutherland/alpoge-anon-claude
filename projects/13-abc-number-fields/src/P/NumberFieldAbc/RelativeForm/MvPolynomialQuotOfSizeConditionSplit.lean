import P.NumberFieldAbc.RelativeForm.ArithmeticVariantsCondition
import P.NumberFieldAbc.UniformEffectiveAlgebra.SupportCoeff

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ChartSizes
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Fintype (card)

namespace MvPolynomialQuotOfSizeCondition

variable {τ Ψ : Type}

def split (P : MvPolynomial (τ ⊕ Ψ) ℤ) : MvPolynomial Ψ (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ Ψ τ (rename Sum.swap P)

def domainGtForm [Fintype Ψ] (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ β ∈ (split P).support, (split P).coeff β * ∏ f, num f ^ β f * den f ^ (g - β f)

theorem evalEqAeval_10 {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q (split P) = aeval (Sum.elim w q) P := by
  have key : (eval₂Hom (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom q).comp
      ((sumAlgEquiv ℤ Ψ τ).toRingHom.comp (rename Sum.swap).toRingHom) =
      (aeval (Sum.elim w q) : MvPolynomial (τ ⊕ Ψ) ℤ →ₐ[ℤ] K).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) ?_
    · simp
    · rintro (t | f) <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]
  exact RingHom.congr_fun key P

theorem logBound_6 {P : MvPolynomial (τ ⊕ Ψ) ℤ} {β : Ψ →₀ ℕ} (hβ : β ∈ (split P).support) (f : Ψ) :
    β f ≤ P.totalDegree := by
  obtain ⟨γ, hγ⟩ := MvPolynomial.ne_zero_iff.mp (mem_support_iff.mp hβ)
  rw [split, sumAlgEquivEqCoeff] at hγ
  have h := totalDegreeBound _ (mem_support_iff.mpr hγ) (Sum.inl f)
  simp only [Finsupp.sumElim_apply, Sum.elim_inl] at h
  exact h.trans (totalDegree_rename_le _ _)

theorem supportLeSupportCoeff_2 (P : MvPolynomial (τ ⊕ Ψ) ℤ) :
    ∑ β ∈ (split P).support, supportCoeff ((split P).coeff β) ≤ supportCoeff P := by
  classical
  set R := rename Sum.swap P
  have hinj : Set.InjOn (fun x : (_ : Ψ →₀ ℕ) × (τ →₀ ℕ) => Finsupp.sumElim x.1 x.2)
      ((split P).support.sigma fun β => ((split P).coeff β).support) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    have h1 : a = a' := by ext i; simpa using DFunLike.congr_fun h (Sum.inl i)
    have h2 : b = b' := by ext i; simpa using DFunLike.congr_fun h (Sum.inr i)
    subst h1 h2
    rfl
  refine le_trans ?_ (supportCoeffBound_9 Sum.swap P)
  unfold supportCoeff
  rw [Finset.sum_sigma']
  calc _ = ∑ x ∈ (split P).support.sigma (fun β => ((split P).coeff β).support),
        (R.coeff (Finsupp.sumElim x.1 x.2)).natAbs :=
        Finset.sum_congr rfl fun x _ => by rw [split, sumAlgEquivEqCoeff]
    _ = ∑ y ∈ ((split P).support.sigma (fun β => ((split P).coeff β).support)).image
        (fun x => Finsupp.sumElim x.1 x.2), (R.coeff y).natAbs :=
            (Finset.sum_image (f := fun y => (R.coeff y).natAbs) hinj).symm
    _ ≤ ∑ y ∈ R.support, (R.coeff y).natAbs := by
        refine Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun x hx => ?_)
        rw [Finset.mem_sigma] at hx
        have h := mem_support_iff.mp hx.2
        rw [split, sumAlgEquivEqCoeff] at h
        exact mem_support_iff.mpr h

theorem boundedDegreeCard_5 [Fintype Ψ] {g e : ℕ} {num den : Ψ → MvPolynomial τ ℤ}
    (hnd : ∀ f, Bounded e (num f) ∧ Bounded e (den f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : Bounded g P) :
    Bounded (g + card Ψ * (g * e)) (domainGtForm g num den P) := by
  have htermImpl : ∀ β ∈ (split P).support,
      Bounded (card Ψ * (g * e)) (∏ f, num f ^ β f * den f ^ (g - β f)) := by
    intro β hβ
    have h := boundedDegreeMembership_3 Finset.univ (fun f => num f ^ β f * den f ^ (g - β f))
        (g := g * e) fun f _ => by
      have hb := boundedDegree_3 (boundedDegree_4 (hnd f).1 (β f)) (boundedDegree_4 (hnd f).2 (g - β f))
      rwa [← add_mul, Nat.add_sub_cancel' ((logBound_6 hβ f).trans hP.1)] at hb
    simpa [Finset.card_univ] using h
  have hcoeff : ∀ β, Bounded g ((split P).coeff β) := fun β =>
    boundedDegreeSumAlgEquiv (boundedDegreeRename hP Sum.swap) β
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun β hβ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (hcoeff β).1 (htermImpl β hβ).1)
  · change supportCoeff _ ≤ _
    calc supportCoeff (domainGtForm g num den P)
        ≤ ∑ β ∈ (split P).support, supportCoeff ((split P).coeff β) * 2 ^ (card Ψ * (g * e)) :=
          (supportCoeffBound _ _).trans (Finset.sum_le_sum fun β hβ =>
            (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul_left _ (htermImpl β hβ).2))
      _ ≤ supportCoeff P * 2 ^ (card Ψ * (g * e)) := by
          rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ (supportLeSupportCoeff_2 P)
      _ ≤ 2 ^ g * 2 ^ (card Ψ * (g * e)) := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + card Ψ * (g * e)) := (pow_add _ _ _).symm

theorem aevalIdentity_83 [Fintype Ψ] {K : Type} [CommRing K] (w : τ → K) (q : Ψ → K) {g : ℕ}
    {num den : Ψ → MvPolynomial τ ℤ}
    (hq : ∀ f, aeval w (den f) * q f = aeval w (num f)) {P : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hP : P.totalDegree ≤ g) :
    aeval w (domainGtForm g num den P) = (∏ f, aeval w (den f)) ^ g * aeval (Sum.elim w q) P := by
  rw [← evalEqAeval_10, eval₂_eq', domainGtForm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [map_mul, map_prod, ← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  congr 1
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le ((logBound_6 hβ f).trans hP)
  rw [map_mul, map_pow, map_pow, ← hq f, hm, Nat.add_sub_cancel_left]
  ring

end MvPolynomialQuotOfSizeCondition

open MvPolynomialQuotOfSizeCondition in
theorem numDen_3 : MvPolynomialQuotOfSizeCondition := by
  intro _ g e τ Ψ K _ _ w q P Q hq hP hQ hAevalGtElim
  choose num den hnum hden hNeInProof hrel using hq
  have hnd : ∀ f, Bounded e (num f) ∧ Bounded e (den f) := fun f => ⟨hnum f, hden f⟩
  have hsize : g + card Ψ * (g * e) ≤ 2 * (g + 1) * (card Ψ * e + 1) := by
    nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le g]
  have hD : (∏ f, aeval w (den f)) ^ g ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun f _ => hNeInProof f)
  refine ⟨domainGtForm g num den P, domainGtForm g num den Q, boundedDegree hsize (boundedDegreeCard_5 hnd hP),
    boundedDegree hsize (boundedDegreeCard_5 hnd hQ), ?_, ?_⟩
  · rw [aevalIdentity_83 w q hrel hQ.1]
    exact mul_ne_zero hD hAevalGtElim
  · rw [aevalIdentity_83 w q hrel hQ.1, aevalIdentity_83 w q hrel hP.1]
    field_simp

end Arithmetic.Variants.Toolkit.ChartSizes

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ChartSizes
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition
open Fintype (card)

namespace NumDenCondition

variable {τ Ψ : Type} [Fintype Ψ]

def domainGtForm (g : ℕ) (num den : Ψ → MvPolynomial τ ℤ) (h : MvPolynomial (τ ⊕ Ψ) ℤ) :
    MvPolynomial τ ℤ :=
  ∑ a ∈ h.support, C (h.coeff a) * (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1 1 *
    ∏ f, num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f)))

theorem supportEqFinsupp {R : Type} [CommRing R] (a : τ ⊕ Ψ →₀ ℕ) (x : τ ⊕ Ψ → R) :
    ∏ i ∈ a.support, x i ^ a i =
      ((Finsupp.sumFinsuppEquivProdFinsupp a).1.prod fun i k => x (Sum.inl i) ^ k) *
        ∏ f, x (Sum.inr f) ^ a (Sum.inr f) := by
  change a.prod (fun i k => x i ^ k) = _
  obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
  rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.prod_sumElim]
  simp only [Function.comp_def, Finsupp.sumElim_inr]
  rw [Finsupp.prod_fintype p.2 _ fun _ => pow_zero _]

theorem aevalIdentity_83 {R : Type} [CommRing R] {g : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g) (u : τ → R) (z : Ψ → R)
    (hz : ∀ f, aeval u (den f) * z f = aeval u (num f)) :
    aeval u (domainGtForm g num den h) = (∏ f, aeval u (den f)) ^ g * aeval (Sum.elim u z) h := by
  classical
  conv_rhs => rw [h.as_sum]
  rw [domainGtForm, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hle : ∀ f, a (Sum.inr f) ≤ g := fun f => (totalDegreeBound h ha _).trans hg
  have hf : ∀ f, aeval u (num f) ^ a (Sum.inr f) * aeval u (den f) ^ (g - a (Sum.inr f)) =
      z f ^ a (Sum.inr f) * aeval u (den f) ^ g := fun f => by
    rw [← hz, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hle f), mul_comm]
  simp only [map_mul, map_prod, map_pow, aeval_C, aeval_monomial, map_one, one_mul, hf]
  change _ = _ * (_ * ∏ i ∈ a.support, Sum.elim u z i ^ a i)
  rw [supportEqFinsupp, Finset.prod_mul_distrib, Finset.prod_pow]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

omit [Fintype Ψ] in
theorem boundedDegreeMonomial {g : ℕ} {h : MvPolynomial (τ ⊕ Ψ) ℤ} (hg : h.totalDegree ≤ g)
    {a : τ ⊕ Ψ →₀ ℕ}
    (ha : a ∈ h.support) : Bounded g (monomial (Finsupp.sumFinsuppEquivProdFinsupp a).1
        (1 : ℤ)) := by
  refine ⟨?_, ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]
    refine le_trans ?_ ((le_totalDegree ha).trans hg)
    obtain ⟨p, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective a
    rw [Equiv.apply_symm_apply, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, Finsupp.sum_sumElim]
    exact Nat.le_add_right _ _
  · change supportCoeff _ ≤ _
    rw [supportCoeffLeNatAbs]
    simpa using Nat.one_le_two_pow

theorem boundedDegreeNum {g e k : ℕ} {num den : MvPolynomial τ ℤ} (hn : Bounded e num)
    (hd : Bounded e den)
    (hk : k ≤ g) : Bounded (g * e) (num ^ k * den ^ (g - k)) := by
  have := boundedDegree_3 (boundedDegree_4 hn k) (boundedDegree_4 hd (g - k))
  rwa [← add_mul, Nat.add_sub_cancel' hk] at this

theorem boundedDegreeMemMul {ι σ : Type} {g G : ℕ} (s : Finset ι) (c : ι → ℤ)
    (T : ι → MvPolynomial σ ℤ)
    (hc : ∑ a ∈ s, (c a).natAbs ≤ 2 ^ g) (hT : ∀ a ∈ s, Bounded G (T a)) :
    Bounded (g + G) (∑ a ∈ s, C (c a) * T a) := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hT a ha).1.trans (Nat.le_add_left _ _)
  · change supportCoeff _ ≤ _
    have htermImpl : ∀ a ∈ s, supportCoeff (C (c a) * T a) ≤ (c a).natAbs * 2 ^ G := fun a ha => by
      refine (supportCoeffBound_2 _ _).trans ?_
      rw [C_apply, supportCoeffLeNatAbs]
      exact Nat.mul_le_mul_left _ (hT a ha).2
    calc supportCoeff (∑ a ∈ s, C (c a) * T a) ≤ ∑ a ∈ s, (c a).natAbs * 2 ^ G :=
          (supportCoeffBound _ _).trans (Finset.sum_le_sum htermImpl)
      _ = (∑ a ∈ s, (c a).natAbs) * 2 ^ G := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ g * 2 ^ G := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (g + G) := (pow_add _ _ _).symm

theorem boundedDegreeCard_5 {g e : ℕ} (num den : Ψ → MvPolynomial τ ℤ)
    (hnd : ∀ f, Bounded e (num f) ∧ Bounded e (den f)) {h : MvPolynomial (τ ⊕ Ψ) ℤ}
    (hh : Bounded g h) :
    Bounded (g + (g + card Ψ * (g * e))) (domainGtForm g num den h) := by
  refine boundedDegreeMemMul h.support (fun a => h.coeff a) _ hh.2 fun a ha =>
    boundedDegree_3 (boundedDegreeMonomial hh.1 ha) ?_
  have := boundedDegreeMembership_3 (Finset.univ : Finset Ψ)
    (fun f => num f ^ a (Sum.inr f) * den f ^ (g - a (Sum.inr f))) fun f _ =>
      boundedDegreeNum (hnd f).1 (hnd f).2 ((totalDegreeBound h ha _).trans hh.1)
  rwa [Finset.card_univ] at this

end NumDenCondition

theorem numDen_2 : NumDenCondition := by
  intro _ g e τ Ψ K S _ _ _ y w num den q q' hnd hy hw cardInProof_136 h hh h0
  have hK := NumDenCondition.aevalIdentity_83 num den hh.1 y q fun f => (hy f).2
  have hS := NumDenCondition.aevalIdentity_83 num den hh.1 w q' fun f => (hw f).2
  have hB : Bounded (2 * (g + 1) * (card Ψ * e + 1)) (NumDenCondition.domainGtForm g num den h) :=
    boundedDegree (by nlinarith [Nat.zero_le (card Ψ * e), Nat.zero_le (card Ψ * g * e)])
      (NumDenCondition.boundedDegreeCard_5 num den hnd hh)
  have h1 := cardInProof_136 _ hB (by rw [hK, h0, mul_zero])
  rw [hS] at h1
  exact ((IsUnit.prod_iff.mpr fun f _ => (hw f).1).pow g).mul_right_eq_zero.mp h1

end Arithmetic.Variants.Toolkit.ChartSizes

end

end

section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ChartSizes
open Arithmetic.One

namespace EtaleCoordinatesEvalIdentity
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem leadIdentity {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem unfoldRingHomEq {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    adjugateEqPerm (M.map f) τ i l = f (adjugateEqPerm M τ i l) :=
  leadIdentity f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoordinates σ s s' r)
  (z : PrimeSubfieldCondition (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem hahnSeriesMemForms : κ.formsImpl (z.map f) = (κ.formsImpl z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [EtaleCoordinates.formsImpl, PrimeSubfieldCondition.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem mvPolynomialIdentity_159 (i : Fin (s + r + 1)) : κ.mvPolynomialInProof_31 (z.map f) i = f (κ.mvPolynomialInProof_31 z i) := by
  unfold EtaleCoordinates.mvPolynomialInProof_31
  rw [hahnSeriesMemForms, leadIdentity]

omit [Fintype σ] [DecidableEq σ] in
theorem intermediateFieldEqAlgebraMap_2 : κ.algebraMapIdentity (z.map f) = f (κ.algebraMapIdentity z) := by
  unfold EtaleCoordinates.algebraMapIdentity
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem mapMatrixIdentity_3 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem matrixGtSnoc (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
    (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [PrimeSubfieldCondition.map]

end EtaleCoordinatesEvalIdentity

open EtaleCoordinatesEvalIdentity in
theorem etaleCoordinatesEvalIdentity : EtaleCoordinatesEvalIdentity := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨mvPolynomialIdentity_159 f κ z, intermediateFieldEqAlgebraMap_2 f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [EtaleCoordinates.evalIdentity_2, mapMatrixIdentity_3, mvPolynomialIdentity_159, intermediateFieldEqAlgebraMap_2, hahnSeriesMemForms, unfoldRingHomEq, matrixGtSnoc, leadIdentity,
          apply_ite f, map_ofNat]
  · simp [EtaleCoordinates.mvPolynomialInProof_4, mapMatrixIdentity_3, mvPolynomialIdentity_159, map_prod]

end Arithmetic.Variants.Toolkit.ChartSizes

end

end

namespace Arithmetic.Variants.Toolkit.ChartSizes
open Arithmetic.One
open Fintype (card)

namespace EtaleCoordinatesShiftCondition

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r : ℕ}

def analyticAtIdentity_3 (κ : EtaleCoordinates σ s s' r) :
    Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r) :=
  (κ.kind, κ.real, κ.e, κ.i₀, κ.τ, κ.B)

omit [Fintype σ] [DecidableEq σ] in
theorem injectiveEtaleCoordinates : Function.Injective (analyticAtIdentity_3 : EtaleCoordinates σ s s' r → _) := by
  rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h
  simp only [analyticAtIdentity_3, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

def univPiFinset_3 (σ : Type) [Fintype σ] [DecidableEq σ] (s s' r W : ℕ) :
    Finset (Fin 3 × Bool × (σ ⊕ Fin r → ℤ) × (σ ⊕ Fin r) × (Fin (s + r) ≃ σ ⊕ Fin r) ×
        (Fin s' → σ ⊕ Fin r)) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(W : ℤ)) W) ×ˢ
    Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ

theorem memProductMemUnivMem {W : ℕ} {κ : EtaleCoordinates σ s s' r} (h : κ.ShiftCondition W) :
    analyticAtIdentity_3 κ ∈ univPiFinset_3 σ s s' r W := by
  simp only [univPiFinset_3, analyticAtIdentity_3, Finset.mem_product, Finset.mem_univ, Fintype.mem_piFinset,
      Finset.mem_Icc, true_and,
    and_true]
  intro l
  have := h.1 l
  omega

theorem cardBound_110 : card (Fin (s + r) ≃ σ ⊕ Fin r) ≤ (card σ + r).factorial := by
  rcases isEmpty_or_nonempty (Fin (s + r) ≃ σ ⊕ Fin r) with _ | ⟨⟨τ⟩⟩
  · simp
  · rw [Fintype.card_equiv τ, Fintype.card_congr τ, Fintype.card_sum, Fintype.card_fin]

theorem cardBound_127 (W : ℕ) : (univPiFinset_3 σ s s' r W).card ≤ arithmeticVariants_3 (card σ + r) s' W := by
  set N := card σ + r
  have hN : card (σ ⊕ Fin r) = N := by simp [N]
  have hIccEqIco : (Finset.Icc (-(W : ℤ)) W).card = 2 * W + 1 := by
    rw [Int.card_Icc]; omega
  have hpi : (Fintype.piFinset fun _ : σ ⊕ Fin r => Finset.Icc (-(W : ℤ)) W).card =
      (2 * W + 1) ^ N := by
    rw [Fintype.card_piFinset, hIccEqIco, Finset.prod_const, Finset.card_univ, hN]
  simp only [univPiFinset_3, Finset.card_product, Finset.card_univ, hpi, Fintype.card_fin,
      Fintype.card_bool,
    Fintype.card_fun, hN]
  have hf : N.factorial ≤ (N + 1) ^ N :=
    (Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left (Nat.le_succ N) N)
  have hs : N ^ s' ≤ (N + 1) ^ s' := Nat.pow_le_pow_left (Nat.le_succ N) s'
  have he := cardBound_110 (σ := σ) (s := s) (r := r)
  have key : N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) ^ (N + s' + 1) := by
    calc N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s' ≤ (N + 1) * (N + 1) ^ N * (N + 1) ^ s' := by
          gcongr
          · exact Nat.le_succ N
          · exact he.trans hf
      _ = (N + 1) ^ (N + s' + 1) := by ring
  unfold arithmeticVariants_3
  calc 3 * (2 * ((2 * W + 1) ^ N * (N * (card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s'))))
      = 6 * (2 * W + 1) ^ N * (N * card (Fin (s + r) ≃ σ ⊕ Fin r) * N ^ s') := by ring
    _ ≤ 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1) := by gcongr

end EtaleCoordinatesShiftCondition

open EtaleCoordinatesShiftCondition in
theorem etaleCoordinatesInjOn : EtaleCoordinatesShiftCondition := by
  intro σ _ _ s s' r W
  have hsub : analyticAtIdentity_3 '' {κ : EtaleCoordinates σ s s' r | κ.ShiftCondition W} ⊆ ↑(univPiFinset_3 σ s s' r W) := by
    rintro _ ⟨κ, hκ, rfl⟩
    exact memProductMemUnivMem hκ
  have hinj : Set.InjOn analyticAtIdentity_3 {κ : EtaleCoordinates σ s s' r | κ.ShiftCondition W} := injectiveEtaleCoordinates.injOn
  refine ⟨Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) hinj, ?_⟩
  rw [← hinj.ncard_image]
  calc (analyticAtIdentity_3 '' {κ : EtaleCoordinates σ s s' r | κ.ShiftCondition W}).ncard ≤
        (↑(univPiFinset_3 σ s s' r W) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (univPiFinset_3 σ s s' r W).card := Set.ncard_coe_finset _
    _ ≤ arithmeticVariants_3 (card σ + r) s' W := cardBound_127 W

end Arithmetic.Variants.Toolkit.ChartSizes
