module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.RelativeInequalityAt2
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.DualNumber

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial TrivSqZeroExt
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem aevalEqInl {R : Type} [CommRing R] [Algebra k R] (ξ finiteIndexInProof : Fin (r + 1) → R)
    (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun m => inl (ξ m) + inr (finiteIndexInProof m) : Fin (r + 1) → DualNumber R) p =
      inl (aeval ξ p) + inr (∑ n, aeval ξ (pderiv n p) * finiteIndexInProof n) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq => rw [map_add, hp, hq]; ext <;> simp [Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, snd_add, snd_inl, snd_inr, fst_add, fst_inl, fst_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, Derivation.leibniz, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, add_zero, zero_add,
        apply_ite (aeval ξ), map_zero, map_one, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul,
        zero_mul, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, Finset.sum_mul]
      rw [add_comm]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun x _ => by ring)

namespace GroupMapIdProjData
variable {T : MvPolynomialGroupMapIdDualNumberData ρ} {t : ℕ} {E : GroupMapIdProjData T t}

private def dualNumber_27 {R : Type} [CommRing R] (w : R) : (DualNumber R)ˣ where
  val := inl 1 + inr w
  inv := inl 1 - inr w
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private def dualNumber_24 (R : Type) [CommRing R] [Algebra k R] (w : R) : DualNumber k →ₐ[k] DualNumber R :=
  PrimeCharPCondition_21.dualNumber_10 ((Algebra.ofId k R).comp (fstHom k k k)) (fun u => algebraMap k R u.snd * w)
    (fun a b => by simp [add_mul]) (fun a b => by simp; ring) (fun c => by simp [algebraMap_eq_inl'])

private theorem dualNumberEqInl_4 (R : Type) [CommRing R] [Algebra k R] (w : R) (u : DualNumber k) :
    dualNumber_24 R w u = inl (algebraMap k R u.fst) + inr (algebraMap k R u.snd * w) := rfl

private theorem unitsDualNumber (R : Type) [CommRing R] [Algebra k R] (w : R) :
    Units.map (dualNumber_24 (k := k) R w : DualNumber k →* DualNumber R) (dualNumber_27 (1 : k)) = dualNumber_27 w := by
  apply Units.ext
  ext <;> simp [dualNumber_27, dualNumberEqInl_4]

private theorem unitsEqDualNumber {R : Type} [CommRing R] [Algebra k R] (u : (DualNumber R)ˣ) :
    u / Units.map (((inlAlgHom k R R).comp (fstHom k R R) : DualNumber R →ₐ[k] DualNumber R) :
      DualNumber R →* DualNumber R) u =
      dualNumber_27 ((u : DualNumber R).snd * ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  apply Units.ext
  have hu : ((u⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst * (u : DualNumber R).fst = 1 := by
    rw [← fst_mul, Units.inv_mul, fst_one]
  rw [div_eq_mul_inv, Units.val_mul, Units.coe_map_inv]
  ext
  · simp [dualNumber_27]; linear_combination hu
  · simp [dualNumber_27, mul_comm]

private theorem oneIdentity_338 {R : Type} [CommRing R] (ε : Option (Fin t × Bool)) :
    secInProof (1 : Fin t → Rˣ) ε = 1 := by
  rcases ε with _ | ⟨j, _ | _⟩ <;> simp [secInProof]

namespace ModelDerivationCondition
variable (D : E.ModelDerivationCondition) {n : ℕ} {ρ' : Fin n → MvPolynomial (Fin (cardCardCarrier r t + 1)) k}

private theorem relativeInequalityAtSec {R : Type} [CommRing R] [Algebra k R] (b : Fin (r + 1))
    (x : {x : Fin (r + 1) → R // x b = 1 ∧ ∀ i, aeval x (ρ i) = 0}) (u : Fin t → Rˣ) :
    D.RelativeInequalityAt (D.sec b R x + E.submoduleLeSum (.ofMul u)) ((index r t).symm (b, b, none)) (D.imLmEqReLm b x.1 u) := by
  refine ⟨Or.inl (by simp [IndexCondition]), ?_⟩
  have hidx : (index r t ((index r t).symm (b, b, none))).1 = b := by simp
  have key : ∀ (b' : Fin (r + 1)) (hb : b' = b) (h' : x.1 b' = 1 ∧ ∀ i, aeval x.1 (ρ i) = 0),
      D.sec b R x = D.sec b' R ⟨x.1, h'⟩ := by
    rintro _ rfl _; rfl
  have hat : T.RelativeInequalityAt (E.proj (D.sec b R x + E.submoduleLeSum (.ofMul u))) (index r t ((index r t).symm (b, b, none))).1 x.1 := by
    rw [hidx, map_add, (E.exact _).2 ⟨_, rfl⟩, add_zero]
    exact D.relativeInequalityAtProj b R x
  refine ⟨x.1, u, hat, congrArg (· + _) (key _ hidx _), ?_⟩
  rw [hidx]

private theorem aevalIdentity_867 (b : Fin (r + 1)) {R : Type} [CommRing R] [Algebra k R] (x : Fin (r + 1) → R)
    (m : Fin (cardCardCarrier r t + 1)) :
    D.imLmEqReLm b x 1 m = aeval x (X (index r t m).2.1 * D.H b (index r t m).1 (index r t m).2.2) := by
  simp [imLmEqReLm, oneIdentity_338]

private theorem groupGtInl (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (hV : D.CardFilterCardCondition ρ') (hC : D.CutOutInWeightImpl ρ')
    {o : Fin (cardCardCarrier r t + 1)} {e : Fin (cardCardCarrier r t + 1) → k}
    (h0 : (D.group hT hV hC).RelativeInequalityAt (0 : E.Pt k) o e) (j : Fin t) :
    ∃ κ : Fin (cardCardCarrier r t + 1) → k, (D.group hT hV hC).RelativeInequalityAt
      (E.submoduleLeSum (.ofMul (Pi.mulSingle j (dualNumber_27 (1 : k))))) o fun a => inl (e a) + inr (κ a) := by
  set G := D.group hT hV hC
  have h1 : (fun i => Units.map (fstHom k k k : DualNumber k →* k) ((Pi.mulSingle j (dualNumber_27 (1 : k)) : Fin t → (DualNumber k)ˣ) i)) = 1 := by
    funext i
    by_cases hij : i = j
    · subst hij; apply Units.ext; simp [dualNumber_27]
    · simp [Pi.mulSingle_apply, hij]
  have hz : E.map (fstHom k k k) (E.submoduleLeSum (.ofMul (Pi.mulSingle j (dualNumber_27 (1 : k))))) = 0 := by
    rw [E.carrierInProof_6, h1, ofMul_one, map_zero]
  have h0Impl : G.RelativeInequalityAt (G.map (fstHom k k k) (E.submoduleLeSum (.ofMul (Pi.mulSingle j (dualNumber_27 (1 : k)))))) o e := by
    change G.RelativeInequalityAt (E.map (fstHom k k k) _) o e
    rw [hz]; exact h0
  obtain ⟨y, hy⟩ := PrimeCharPCondition_21.existsRelativeInequalityAt_4 G (fstHom k k k) (fun u => ⟨inl u, rfl⟩)
    (fun s hs => PrimeCharPCondition_21.isNilpotentInProof_5 hs) _ ⟨e, h0Impl⟩
  have hfst := PrimeCharPCondition_21.xEqY_13 G (G.relativeInequalityAtIff_2 (fstHom k k k) hy) h0Impl
  refine ⟨fun a => (y a).snd, PrimeCharPCondition_21.eqUpdateIffEq G hy (funext fun a => ?_)⟩
  have := congrFun hfst a
  ext <;> simp_all

private theorem groupGtInl_2 (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (hV : D.CardFilterCardCondition ρ') (hC : D.CutOutInWeightImpl ρ')
    {o : Fin (cardCardCarrier r t + 1)} {e : Fin (cardCardCarrier r t + 1) → k}
    (h0 : (D.group hT hV hC).RelativeInequalityAt (0 : E.Pt k) o e) {κ : Fin t → Fin (cardCardCarrier r t + 1) → k}
    (hκ : ∀ j, (D.group hT hV hC).RelativeInequalityAt (E.submoduleLeSum (.ofMul (Pi.mulSingle j (dualNumber_27 (1 : k))))) o
      fun a => inl (e a) + inr (κ j a))
    {R : Type} [CommRing R] [Algebra k R] (w : Fin t → R) :
    (D.group hT hV hC).RelativeInequalityAt (E.submoduleLeSum (.ofMul fun i => dualNumber_27 (w i))) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j, algebraMap k R (κ j a) * w j) := by
  set G := D.group hT hV hC
  have ht := PrimeCharPCondition_21.dualNumberInlAlgHom G h0
  have key : ∀ s : Finset (Fin t), G.RelativeInequalityAt (E.submoduleLeSum (.ofMul fun i => if i ∈ s then dualNumber_27 (w i) else 1)) o
      fun a => inl (algebraMap k R (e a)) + inr (∑ j ∈ s, algebraMap k R (κ j a) * w j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false, Finset.sum_empty]
      rw [show (Additive.ofMul fun _ : Fin t => (1 : (DualNumber R)ˣ)) = 0 from ofMul_one, map_zero]
      exact PrimeCharPCondition_21.eqUpdateIffEq G (PrimeCharPCondition_21.relativeInequalityAtGtAlgebraMap G h0 _) (funext fun a => by ext <;> simp [algebraMap_eq_inl'])
    | insert j s hj ih =>
      have hsplit : (fun i => if i ∈ insert j s then dualNumber_27 (w i) else 1) =
          (fun i => if i ∈ s then dualNumber_27 (w i) else 1) *
            fun i => Units.map (dualNumber_24 (k := k) R (w j) : DualNumber k →* DualNumber R) ((Pi.mulSingle j (dualNumber_27 (1 : k)) : Fin t → (DualNumber k)ˣ) i) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hj, unitsDualNumber]
        · simp [hij, Pi.mulSingle_apply]
      rw [hsplit, ofMul_mul, map_add, ← E.carrierInProof_6]
      have h2 := PrimeCharPCondition_21.eqUpdateIffEq G (G.relativeInequalityAtIff_2 (dualNumber_24 (k := k) R (w j)) (hκ j))
        (funext fun a => by simp [dualNumberEqInl_4] :
          (fun a => dualNumber_24  (k := k) R (w j) (inl (e a) + inr (κ j a))) =
            fun a => inl (algebraMap k R (e a)) + inr (algebraMap k R (κ j a) * w j))
      exact PrimeCharPCondition_21.eqUpdateIffEq G (ht R _ _ _ _ ih h2) (funext fun a => by rw [Finset.sum_insert hj, add_comm (algebraMap k R (κ j a) * w j)])
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this

theorem dualNumberEqAeval (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (hV : D.CardFilterCardCondition ρ') (hC : D.CutOutInWeightImpl ρ') {o : Fin (cardCardCarrier r t + 1)}
    {e : Fin (cardCardCarrier r t + 1) → k} (h0 : (D.group hT hV hC).RelativeInequalityAt (0 : E.Pt k) o e)
    {c : Fin (cardCardCarrier r t + 1) → Fin (cardCardCarrier r t + 1) → Fin (cardCardCarrier r t + 1) →
      MvPolynomial (Fin (cardCardCarrier r t + 1)) k}
    (groupInProof_3 : (D.group hT hV hC).DualNumberRelativeInequalityAt o e c) (a : Fin (cardCardCarrier r t + 1)) (l : Fin (r + 1)) :
    ∃ (P : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (κ : Fin t → k),
      ∀ (R : Type) [CommRing R] [Algebra k R] (ξ finiteIndexInProof : Fin (r + 1) → R) (U : Fin t → (DualNumber R)ˣ),
        ξ l = 1 → finiteIndexInProof l = 0 → (∀ i, aeval (fun m => inl (ξ m) + inr (finiteIndexInProof m) : Fin (r + 1) → DualNumber R) (ρ i) = 0) →
        ∑ m, aeval (fun m => (D.imLmEqReLm l (fun m => inl (ξ m) + inr (finiteIndexInProof m)) U m).fst)
            (c a ((index r t).symm (l, l, none)) m) * (D.imLmEqReLm l (fun m => inl (ξ m) + inr (finiteIndexInProof m)) U m).snd =
          ∑ m, aeval ξ (P m) * finiteIndexInProof m +
            ∑ j, algebraMap k R (κ j) * ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst) := by
  choose κ hκ using fun j => groupGtInl D hT hV hC h0 j
  set G := D.group hT hV hC
  set c0 := (index r t).symm (l, l, none)
  set Y : Fin (cardCardCarrier r t + 1) → MvPolynomial (Fin (r + 1)) k :=
    fun m => X (index r t m).2.1 * D.H l (index r t m).1 (index r t m).2.2 with hY
  refine ⟨fun n => ∑ m, bind₁ Y (c a c0 m) * pderiv n (Y m), fun j => κ j a, ?_⟩
  intro R _ _ ξ finiteIndexInProof U hl hl' hρ
  set constantCoeffDivisibility : Fin (r + 1) → DualNumber R := fun m => inl (ξ m) + inr (finiteIndexInProof m) with dualNumberInl
  have hxd : constantCoeffDivisibility l = 1 ∧ ∀ i, aeval constantCoeffDivisibility (ρ i) = 0 := ⟨by simp [constantCoeffDivisibility, hl, hl'], hρ⟩
  let π : DualNumber R →ₐ[k] DualNumber R := (inlAlgHom k R R).comp (fstHom k R R)
  have hπ : ∀ v, π v = inl v.fst := fun v => rfl
  have algebraMapInProof_147 : ∀ u : Fin t → (DualNumber R)ˣ, G.RelativeInequalityAt (D.sec l _ ⟨constantCoeffDivisibility, hxd⟩ + E.submoduleLeSum (.ofMul u) -
      E.map π (D.sec l _ ⟨constantCoeffDivisibility, hxd⟩ + E.submoduleLeSum (.ofMul u))) o fun a => inl (algebraMap k R (e a)) +
        inr (∑ m, aeval (fun m => (D.imLmEqReLm l constantCoeffDivisibility u m).fst) (c a c0 m) * (D.imLmEqReLm l constantCoeffDivisibility u m).snd) := by
    intro u
    have hP := relativeInequalityAtSec D l ⟨constantCoeffDivisibility, hxd⟩ u
    refine groupInProof_3 R c0 _ _ _ _ (PrimeCharPCondition_21.eqUpdateIffEq G hP (funext fun m => (inl_fst_add_inr_snd_eq _).symm)) ?_
    exact PrimeCharPCondition_21.eqUpdateIffEq G (G.relativeInequalityAtIff_2 π hP) (funext fun m => hπ _)
  have h1 := algebraMapInProof_147 U
  have hS := algebraMapInProof_147 1
  rw [ofMul_one, map_zero, add_zero] at hS
  have hB : G.RelativeInequalityAt (E.submoduleLeSum (.ofMul U) - E.map π (E.submoduleLeSum (.ofMul U))) o fun a => inl (algebraMap k R (e a)) +
      inr (∑ j, algebraMap k R (κ j a) *
        ((U j : DualNumber R).snd * (((U j)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
    have hU : E.submoduleLeSum (.ofMul U) - E.map π (E.submoduleLeSum (.ofMul U)) = E.submoduleLeSum (.ofMul fun i =>
        dualNumber_27 ((U i : DualNumber R).snd * (((U i)⁻¹ : (DualNumber R)ˣ) : DualNumber R).fst)) := by
      rw [E.carrierInProof_6, ← map_sub, ← ofMul_div]
      congr 1
      congr 1
      funext i
      rw [Pi.div_apply]
      exact unitsEqDualNumber (U i)
    rw [hU]
    exact groupGtInl_2 D hT hV hC h0 hκ _
  have hsum := PrimeCharPCondition_21.dualNumberInlAlgHom G h0 R _ _ _ _ hS hB
  have heq : D.sec l _ ⟨constantCoeffDivisibility, hxd⟩ + E.submoduleLeSum (.ofMul U) - E.map π (D.sec l _ ⟨constantCoeffDivisibility, hxd⟩ + E.submoduleLeSum (.ofMul U)) =
      (D.sec l _ ⟨constantCoeffDivisibility, hxd⟩ - E.map π (D.sec l _ ⟨constantCoeffDivisibility, hxd⟩)) +
        (E.submoduleLeSum (.ofMul U) - E.map π (E.submoduleLeSum (.ofMul U))) := by
    rw [map_add]; abel
  have h2 := congrArg TrivSqZeroExt.snd
    (congrFun (PrimeCharPCondition_21.xEqY_13 G h1 ((congrArg (fun P => G.RelativeInequalityAt P o _) heq).mpr hsum)) a)
  simp only [snd_add, snd_inl, snd_inr, zero_add] at h2
  rw [h2]
  congr 1
  have hc : ∀ m, D.imLmEqReLm l constantCoeffDivisibility 1 m = inl (aeval ξ (Y m)) + inr (∑ n, aeval ξ (pderiv n (Y m)) * finiteIndexInProof n) :=
    fun m => by rw [aevalIdentity_867, aevalEqInl]
  have hb : ∀ p, aeval (fun m => aeval ξ (Y m)) p = aeval ξ (bind₁ Y p) := fun p => (aeval_bind₁ _ _ _).symm
  simp only [hc, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add, hb]
  simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end ModelDerivationCondition
end GroupMapIdProjData
end Corollaries.LogCotangent
