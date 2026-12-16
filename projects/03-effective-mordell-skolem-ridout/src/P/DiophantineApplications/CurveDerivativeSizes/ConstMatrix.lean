module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition6
public import P.DiophantineApplications.CurveDerivativeSizes.InrKernel
public import P.DiophantineApplications.FunctionSizeBounds.FactorialInvMulChoose

@[expose] public section

noncomputable section

namespace Corollaries.Curves

open NumberField Module Polynomial IntermediateField Arithmetic.V Finset

namespace NumberFieldCardCarrierCondition_9

section leibnizInProof

variable {R F : Type} [Field R] [Field F] (z : PointImpl R F)

private theorem pointEq {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [PointImpl.val, h]

private theorem addNePadicValRat {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [pointEq z ha, pointEq z hb, pointEq z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem algebraMapInProof_2 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [pointEq z ha, pointEq z hb, pointEq z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem mapNegNegMemEq {a : R} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [pointEq z ha, pointEq z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem, ← map_one z.φ]
  rfl

private theorem algebraMapEqSum {ι : Type} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, f i ∈ z.A) :
    ∑ i ∈ s, f i ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨z.A.zero_mem, by simpa using valueEqZero_2 z⟩
  | insert i s hi ih =>
    have h' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self i s)
    rw [sum_insert hi, sum_insert hi]
    exact ⟨z.A.add_mem hi' h'.1, by rw [addNePadicValRat z hi' h'.1, h'.2]⟩

end leibnizInProof

section Pullback

variable {F R M : Type} [Field F] [CharZero F] [Field R] [CharZero R] [Algebra F R]

private def monoZeroMem_3 (z : PointImpl R F) (hc : ∀ c : F, algebraMap F R c ∈ z.A ∧ z.val (algebraMap F R c) = c)
    {L : ℕ} (S : ProjectiveVarietiesCondition_2 F M L) : ProjectiveVarietiesCondition_2 R M L where
  V α ρ l := {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
  mono α ρ ρ' l l' hρ hl a ha := ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
  zero_mem α ρ l := ⟨z.A.zero_mem, by rw [valueEqZero_2]; exact S.zero_mem α ρ l⟩
  one_mem := ⟨z.A.one_mem, by rw [valuationEqOne]; exact S.one_mem⟩
  neg_mem α ρ l a ha := ⟨z.A.neg_mem ha.1, by rw [mapNegNegMemEq z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
  add_mem α ρ l a b ha hb :=
    ⟨z.A.add_mem ha.1 hb.1, by rw [addNePadicValRat z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
  mul_mem α β ρ ρ' l l' a b ha hb :=
    ⟨z.A.mul_mem ha.1 hb.1, by rw [algebraMapInProof_2 z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
  inv_mem j hj := by
    have h := hc ((j : ℚ)⁻¹ : F)
    have e : algebraMap ℚ R (j : ℚ)⁻¹ = algebraMap F R ((j : ℚ)⁻¹ : F) := by simp
    refine ⟨e ▸ h.1, ?_⟩
    rw [e, h.2]
    simpa using S.inv_mem j hj

end Pullback

section IntermediateFieldAlgebraicCondition

private theorem sumIdentity_132 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (δ : Derivation R A A)
    (n : ℕ) {ι : Type} (s : Finset ι) (f : ι → A) : δ^[n] (∑ i ∈ s, f i) = ∑ i ∈ s, δ^[n] (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

private theorem powIdentity_1079 {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (δ : Derivation R A A) {c : A} (hc : δ c = 0) (n : ℕ) (u : A) : δ^[n] (u * c) = δ^[n] u * c := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Derivation.leibniz, hc, smul_zero, zero_add,
      smul_eq_mul, mul_comm c, ih]

private theorem algebraMapMembership_24 {R M : Type} [Field R] [CharZero R] {L : ℕ} (S : ProjectiveVarietiesCondition_2 R M L) {j : ℕ}
    (hj : j ≤ L) : (j.factorial : R)⁻¹ ∈ S.V 0 0 j := by
  induction j with
  | zero => simpa using S.one_mem
  | succ j ih =>
    have h1 := S.inv_mem (j + 1) hj
    have h := S.mul_mem _ _ _ _ _ _ _ _ (ih (by omega)) h1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]
    simpa using h

variable {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {M : Type} [DecidableEq M]
  (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M))

private theorem inrEqZero_23 (l : M) {u : P.L} (hu : u ∈ P.intermediateFieldGt (Set.range Sum.inl)) :
    P.pd (.inr l) u = 0 := by
  induction hu using IntermediateField.adjoin_induction with
  | mem u hu =>
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hu
    rw [P.hEqInProof]
    simp
  | algebraMap c => exact Derivation.map_algebraMap _ _
  | add u v _ _ hu hvImpl => rw [map_add, hu, hvImpl, add_zero]
  | inv u _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul u v _ _ h₁ h₂ => rw [Derivation.leibniz, h₁, h₂, smul_zero, smul_zero, add_zero]

private theorem inrIdentity_21 (i : M) (f : K) (r : ℕ) :
    (P.pd (.inr i))^[r] (P.x (.inr i) f) = P.x (.inr i) ((⇑𝓑.D)^[r] f) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, P.hEqInProof, ↓reduceIte]

private theorem aevalIffEqMatrix_7 (a j : 𝓑.CardCarrier) :
    aevalIff_8 P a (P.x (.inl j) 𝓑.t) = (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a j := by
  simp only [aevalIff_8, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul, P.hEqInProof,
    Sum.inl.injEq, 𝓑.hOneIdentity, map_one]
  simp

private theorem inrIdentity_51 (l : M) (j : 𝓑.CardCarrier) (n : ℕ) :
    (P.pd (.inr l))^[n] (inlIdentityInr P l j) = ∑ a, P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a)) *
      (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a j := by
  rw [inlIdentityInr, sumIdentity_132]
  refine sum_congr rfl fun a _ => ?_
  rw [aevalIffEqMatrix_7, powIdentity_1079 _ (inrEqZero_23 P l (CardCarrierPowerSeriesCondition.matrixMemRange P a j)), inlIdentity,
    inrIdentity_21]

end IntermediateFieldAlgebraicCondition

section Values

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K} {y : K} {H : ℝ}
  {q : 𝓑.CardCarrier → pointsImpl F K} {M : Type} [DecidableEq M] {x : M → pointsImpl F K} {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ M)}
  {z : PointImpl P.L F}

private theorem inlDualMem (hPl : ∀ j, MvPolynomialLenData 𝓑 y H (q j)) (j : 𝓑.CardCarrier) (b : 𝓑.CardCarrier) : 𝓑.s b ∈ (q j).1 := by
  have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
  have hd := ((hPl j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private theorem detIdentity_12 (hPl : ∀ j, MvPolynomialLenData 𝓑 y H (q j)) (hN : ConstAlgebraMapClosedNData 𝓑 q) (hz : DerivationPointPointsErrData P z (Sum.elim q x))
    (a j : 𝓑.CardCarrier) : (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a j ∈ z.A ∧
      z.val ((Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a j) = matrixCardCarrier 𝓑 q a j := by
  have hm : ∀ j b, inlIdentity P (.inl j) b ∈ z.A := fun j b => (hz.mem (.inl j) _ (inlDualMem hPl j b)).1
  let N : Matrix 𝓑.CardCarrier 𝓑.CardCarrier z.A := Matrix.of fun j b => ⟨inlIdentity P (.inl j) b, hm j b⟩
  have hN' : (Matrix.of fun j b => inlIdentity P (.inl j) b) = z.A.subtype.mapMatrix N := by
    ext
    rfl
  have hV : z.φ.mapMatrix N = Matrix.of fun j b => valueImpl (q j) (𝓑.s b) := by
    ext j b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    show z.φ ⟨inlIdentity P (.inl j) b, hm j b⟩ = _
    rw [← pointEq z (hm j b)]
    exact (hz.mem (.inl j) _ (inlDualMem hPl j b)).2
  have hRangeNotMem : z.φ N.det = (Matrix.of fun j b => valueImpl (q j) (𝓑.s b)).det := by
    rw [RingHom.map_det, hV]
  have hdA : (N.det : P.L) ∈ z.A := N.det.2
  have hd0Impl : z.val (N.det : P.L) ≠ 0 := by
    rw [pointEq z hdA]
    exact hRangeNotMem ▸ hN.2.2
  have hNeInProof : (N.det : P.L) ≠ 0 := fun h => hd0Impl (by rw [h, valueEqZero_2])
  have hMulEqMatrix : (N.det : P.L)⁻¹ ∈ z.A := hz.inv _ hdA hd0Impl
  have hMatrixDistinct_2 : z.val ((N.det : P.L)⁻¹) = (z.φ N.det)⁻¹ := by
    have h1 : z.val ((N.det : P.L)⁻¹ * N.det) = 1 := by rw [inv_mul_cancel₀ hNeInProof]; exact valuationEqOne z
    rw [algebraMapInProof_2 z hMulEqMatrix hdA, pointEq z hdA] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hentry : (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a j = (N.det : P.L)⁻¹ * (N.adjugate a j : P.L) := by
    rw [hN', Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rfl
  have hAdjugateIdentity : (N.adjugate a j : P.L) ∈ z.A := (N.adjugate a j).2
  rw [hentry]
  refine ⟨z.A.mul_mem hMulEqMatrix hAdjugateIdentity, ?_⟩
  rw [algebraMapInProof_2 z hMulEqMatrix hAdjugateIdentity, hMatrixDistinct_2, pointEq z hAdjugateIdentity, matrixCardCarrier, Matrix.inv_def, ← hV,
    ← RingHom.map_adjugate, ← RingHom.map_det, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    smul_eq_mul, Ring.inverse_eq_inv']

end Values

private theorem sMemSubmodule {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : ProjectiveVarietiesCondition_2 R M L) {a : R}
    {α α' : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} (h : a ∈ S.V α ρ l) (hα : α = α') (hρ : ρ ≤ ρ') (hl : l ≤ l') :
    a ∈ S.V α' ρ' l' :=
  hα ▸ S.mono α ρ ρ' l l' hρ hl h

private theorem valueIdentity_50 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (hVal : DerivationValuationCondition)
    (O : pointsImpl F K) {ι : Type} (s : Finset ι) (f : ι → K) (c : ι → F) (hf : ∀ i, f i ∈ O.1) :
    valueImpl O (∑ i ∈ s, f i * algebraMap F K (c i)) = ∑ i ∈ s, valueImpl O (f i) * c i := by
  obtain ⟨φ, hφ, hc, -⟩ := (hVal F K).1 O
  have hmem : ∑ i ∈ s, f i * algebraMap F K (c i) ∈ O.1 := sum_mem fun i _ => mul_mem (hf i) (O.2.1 _)
  have e : (⟨_, hmem⟩ : O.1) = ∑ i ∈ s, (⟨f i, hf i⟩ : O.1) * ⟨algebraMap F K (c i), O.2.1 _⟩ := by
    ext
    simp
  rw [← hφ ⟨_, hmem⟩, e, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, hφ, hφ, hc]

end NumberFieldCardCarrierCondition_9

open NumberFieldCardCarrierCondition_9 in
theorem constMatrix_2 : NumberFieldCardCarrierCondition_9 := by
  intro hVal argumentInProof_13 F K _ _ _ _ 𝓑 y H q Γ M _ _ x L S P z Y e Φ hPl hN hΓ hx hz hT he hΦ l n a b hltImpl
  classical
  let S' := monoZeroMem_3 z hz.const S
  change Φ.matrixInProof_169 (Y.valuationEqOne_2 l n) a b ∈ S'.V _ _ _
  have hiterImpl : ∀ {f : K}, f ∈ Γ → ∀ r : ℕ, (⇑𝓑.D)^[r] f ∈ (x l).1 := by
    intro f hf r
    induction r with
    | zero => exact (hT.deriv l f hf).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact hx l _ ih
  have hderImpl : ∀ {f : K}, f ∈ Γ → ∀ {r : ℕ}, r ≤ L →
      P.x (.inr l) ((⇑𝓑.D)^[r] f) ∈ S'.V (Pi.single l (r : ℤ)) 1 0 := by
    intro f hf r hr
    obtain ⟨hA, hvImpl⟩ := hz.mem (.inr l) _ (hiterImpl hf r)
    exact ⟨hA, by rw [hvImpl]; exact (hT.deriv l f hf).2 r hr⟩
  have hcst : ∀ {c : F}, DualCardCondition 𝓑 q c → c ∈ S.V 0 1 0 := by
    intro c hc
    have hf := hΓ.2.2.2.2.2 c hc
    have h := (hT.deriv l _ hf).2 0 (Nat.zero_le _)
    rw [Function.iterate_zero, id, ((hVal F K).1 (x l)).choose_spec.2.1 c] at h
    simpa using h
  have honeImpl : (1 : P.L) ∈ S'.V (Pi.single l 1) 1 0 := by
    have h := hderImpl hΓ.1 (r := 1) (by omega)
    simpa [𝓑.hOneIdentity] using h
  have hK : ∀ j, Φ.matrixInProof_169 (Y.kernel (.inl j)) a b ∈ S'.V 0 1 0 := by
    intro j
    rw [hΦ]
    obtain ⟨φ, hφ, hc, hinv⟩ := (hVal F K).1 (q j)
    have ht := ((hPl j).2.2 𝓑.t (Or.inl rfl)).1
    have hE : algebraMap F K (e : F) ∈ (q j).1 := (q j).2.1 _
    have hden : algebraMap F K (e : F) - 𝓑.t ∈ (q j).1 := sub_mem hE ht
    have hRangeNotMem : valueImpl (q j) (algebraMap F K (e : F) - 𝓑.t) ≠ 0 := by
      have e1 : (⟨_, hden⟩ : (q j).1) = ⟨_, hE⟩ - ⟨𝓑.t, ht⟩ := rfl
      rw [← hφ ⟨_, hden⟩, e1, map_sub, hφ, hφ, hc]
      exact sub_ne_zero.2 (hN.2.1 j e he).symm
    have hnum : ∑ l', 𝓑.dual l' * algebraMap F K ((𝓑.table l' b a).eval (e : F)) ∈ (q j).1 :=
      sum_mem fun l' _ => mul_mem ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l', rfl⟩)))).1 ((q j).2.1 _)
    have hf : dualAlgebraMap 𝓑 e a b ∈ (q j).1 := by
      rw [dualAlgebraMap, div_eq_mul_inv]
      exact mul_mem hnum (hinv _ hRangeNotMem)
    obtain ⟨hA, hvImpl⟩ := hz.mem (.inl j) _ hf
    refine ⟨hA, ?_⟩
    rw [hvImpl]
    exact hcst (Or.inl ⟨j, _, Or.inr (Or.inr (Or.inr ⟨e, he, a, b, rfl⟩)), rfl⟩)
  have hspImpl : ∀ j, (P.pd (.inr l))^[n] (inlIdentityInr P l j) ∈ S'.V (Pi.single l (n : ℤ)) 1 0 := by
    intro j
    rw [inrIdentity_51]
    have hs : ∀ a', (⇑𝓑.D)^[n] (𝓑.s a') ∈ (x l).1 := fun a' => hiterImpl (hΓ.2.2.1 a') n
    have htermImpl : ∀ a', P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) ∈ z.A ∧
        z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a'))) = valueImpl (x l) ((⇑𝓑.D)^[n] (𝓑.s a')) :=
      fun a' => hz.mem (.inr l) _ (hs a')
    have hmem : ∀ a' ∈ (univ : Finset 𝓑.CardCarrier), P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a' j ∈ z.A :=
      fun a' _ => z.A.mul_mem (htermImpl a').1 (detIdentity_12 hPl hN hz a' j).1
    obtain ⟨hsA, hsvImpl⟩ := algebraMapEqSum z _ _ hmem
    refine ⟨hsA, ?_⟩
    rw [hsvImpl]
    have hFactorialInrIdentity : (⇑𝓑.D)^[n] (algebraMapInProof_30 𝓑 q j) =
        ∑ a', (⇑𝓑.D)^[n] (𝓑.s a') * algebraMap F K (matrixCardCarrier 𝓑 q a' j) := by
      rw [algebraMapInProof_30, sumIdentity_132]
      refine sum_congr rfl fun a' _ => ?_
      rw [mul_comm, powIdentity_1079 _ (Derivation.map_algebraMap _ _)]
    have hvalImpl : ∑ a', z.val (P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a')) *
        (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a' j) = valueImpl (x l) ((⇑𝓑.D)^[n] (algebraMapInProof_30 𝓑 q j)) := by
      rw [hFactorialInrIdentity, valueIdentity_50 hVal (x l) _ _ _ hs]
      refine sum_congr rfl fun a' _ => ?_
      rw [algebraMapInProof_2 z (htermImpl a').1 (detIdentity_12 hPl hN hz a' j).1, (htermImpl a').2, (detIdentity_12 hPl hN hz a' j).2]
    rw [hvalImpl]
    exact (hT.deriv l _ (hΓ.2.2.2.1 j).1).2 n (by omega)
  have hentry := congrFun (congrFun (Arithmetic.CurveFunctionFields.inrKernel F K 𝓑 M P Y e Φ l n) a) b
  rw [hentry]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.sum_apply, smul_eq_mul]
  rw [Rat.smul_def]
  push_cast
  have hsplit : (P.pd (.inr l))^[n] (Φ.matrixInProof_169 (Y.kernel (.inr l)) a b) -
      ∑ j, (P.pd (.inr l))^[n] (inlIdentityInr P l j) * Φ.matrixInProof_169 (Y.kernel (.inl j)) a b =
      (P.pd (.inr l))^[n] (Φ.matrixInProof_169 (Y.kernel (.inr l)) a b) * 1 +
        -∑ j, (P.pd (.inr l))^[n] (inlIdentityInr P l j) * Φ.matrixInProof_169 (Y.kernel (.inl j)) a b * 1 := by
    simp [sub_eq_add_neg]
  rw [hsplit]
  have hA : (P.pd (.inr l))^[n] (Φ.matrixInProof_169 (Y.kernel (.inr l)) a b) * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.CardCarrier) := by
    rw [hΦ, inrIdentity_21]
    exact sMemSubmodule S' (S'.mul_mem _ _ _ _ _ _ _ _ (hderImpl (hΓ.2.2.2.2.1 e he a b) (r := n) (by omega)) honeImpl)
      (Pi.single_add l _ _).symm (by norm_num) (by omega)
  have hB : ∑ j, (P.pd (.inr l))^[n] (inlIdentityInr P l j) * Φ.matrixInProof_169 (Y.kernel (.inl j)) a b * 1 ∈
      S'.V (Pi.single l ((n : ℤ) + 1)) 3 (Fintype.card 𝓑.CardCarrier) := by
    have h := (argumentInProof_13 P.L M L S').1 𝓑.CardCarrier univ
      (fun j => (P.pd (.inr l))^[n] (inlIdentityInr P l j) * Φ.matrixInProof_169 (Y.kernel (.inl j)) a b * 1)
      (Pi.single l (n : ℤ) + 0 + Pi.single l 1) 3 0 (Fintype.card 𝓑.CardCarrier)
      (by rw [card_univ]; exact (Nat.lt_two_pow_self).le)
      (fun j _ => sMemSubmodule S' (S'.mul_mem _ _ _ _ _ _ _ _ (S'.mul_mem _ _ _ _ _ _ _ _ (hspImpl j) (hK j)) honeImpl)
        rfl (by norm_num) le_rfl)
    exact sMemSubmodule S' h (by rw [add_zero, ← Pi.single_add]) le_rfl (by omega)
  have hsum := S'.add_mem _ _ _ _ _ hA (S'.neg_mem _ _ _ _ hB)
  have hfac := algebraMapMembership_24 S' (j := n) (by omega)
  exact sMemSubmodule S' (S'.mul_mem _ _ _ _ _ _ _ _ hfac hsum) (zero_add _) (by norm_num) (by omega)

end Corollaries.Curves
