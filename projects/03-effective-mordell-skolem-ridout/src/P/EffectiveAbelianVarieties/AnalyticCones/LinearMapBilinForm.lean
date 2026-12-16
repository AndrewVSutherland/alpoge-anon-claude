import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.StarInj

namespace subgroupInProof_3

open AlgebraicNumberSetting ComplexTori ChartsAndUniformization ThetaCharacteristics.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : snocLast} [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier n → AlgebraicNumbers}
  {Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (ZmultiplesCarrier n)} {R : Finset (ZmultiplesCarrier n)} {F : V n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure AddSubgroupMorGtMatrixAltData (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  mvPolynomialEqDet : ∀ i j, β (u i) (u j) = 0
  morGt : ∀ i j, β (v i) (v j) = 0
  matrixInProof_113 : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem AddSubgroupMorGtMatrixAltData.adjoinEqTop (alt : ∀ x y, β x y = -β y x) (G : AddSubgroupMorGtMatrixAltData β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.morGt, G.matrixInProof_113] using congrArg (fun x => β x (v i)) ha
  · simpa [G.mvPolynomialEqDet, G.matrixInProof_113] using congrArg (β (u i)) ha

theorem AddSubgroupMorGtMatrixAltData.polynomialIdentity_2 (alt : ∀ x y, β x y = -β y x) (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : AddSubgroupMorGtMatrixAltData β Λ u v) {w : W} (hΛ : w ∈ Λ)
    (hw : T.starInProof_4 β u v w ≠ 0) : ∃ u' v' : Option κ → W, AddSubgroupMorGtMatrixAltData β Λ u' v' := by
  have valuationIff_5 : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.matrixInProof_113]; split_ifs <;> simp
  have supportIdentity : ∀ w j, β (T.starInProof_4 β u v w) (u j) = 0 ∧ β (T.starInProof_4 β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [T.starInProof_4, LinearMap.sum_apply, G.mvPolynomialEqDet, G.morGt, G.matrixInProof_113, valuationIff_5]
  have smImpl : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, T.starInProof_4 β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => smImpl hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => smImpl hw (G.mem i).1 (G.mem i).2))
  have hx := supportIdentity w
  have hx' := mem w hΛ
  generalize T.starInProof_4 β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, y1Impl, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := supportIdentity y
  have a : β x (T.starInProof_4 β u v y) = d := by simp [T.starInProof_4, hx, y2]
  have hy' := mem y y1Impl
  generalize T.starInProof_4 β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have equivPerm : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, equivPerm hx, G.mvPolynomialEqDet]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, equivPerm hy, G.morGt]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, equivPerm hy, G.matrixInProof_113]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem valueEqZero_477 [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      AddSubgroupMorGtMatrixAltData β Λ u v ∧ ∀ w ∈ Λ, T.starInProof_4 β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      AddSubgroupMorGtMatrixAltData β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.polynomialIdentity_2 alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.adjoinEqTop alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def basisInProof_5 (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (ZmultiplesCarrier n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def linearMapBilinForm_3 (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (ZmultiplesCarrier n) :=
  LinearMap.mk₂ ℚ subIsSymm (fun _ _ _ => by simp [subIsSymm]; ring) (fun _ _ _ => by simp [subIsSymm]; ring)
    (fun _ _ _ => by simp [subIsSymm]; ring) fun _ _ _ => by simp [subIsSymm]; ring

omit [DecidableEq n] in
theorem basisEqElim (a : ZmultiplesCarrier n) : ∀ i, (basisInProof_5 n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [basisInProof_5]

theorem basisIdentity (a : ZmultiplesCarrier n) (i : n) :
    subIsSymm a (basisInProof_5 n (.inr i)) = a.1 i ∧ subIsSymm a (basisInProof_5 n (.inl i)) = -a.2 i := by
  simp [basisInProof_5, subIsSymm, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem dotProductCommEq_6 (a b : ZmultiplesCarrier n) : linearMapBilinForm_3 n a b = -linearMapBilinForm_3 n b a := by
  simp [linearMapBilinForm_3, subIsSymm, dotProduct_comm]

omit [DecidableEq n] in
theorem submoduleIffBasis {a : ZmultiplesCarrier n} : a ∈ submoduleInProof_19 n ↔ ∀ i, ∃ z : ℤ, (basisInProof_5 n).repr a i = z := by
  simp [submoduleInProof_19, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, basisEqElim,
    eq_comm]

theorem matrixMembership_24 (i) : basisInProof_5 n i ∈ submoduleInProof_19 n := submoduleIffBasis.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem zIdentity_12 {a b : ZmultiplesCarrier n} (ha : a ∈ submoduleInProof_19 n) (hb : b ∈ submoduleInProof_19 n) : ∃ z : ℤ, subIsSymm a b = z := by
  choose x hx using submoduleIffBasis.1 ha
  choose y hy using submoduleIffBasis.1 hb
  simp only [basisEqElim] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [subIsSymm, dotProduct, ← hx, ← hy]

theorem aEqZero_25 {ι : Type} (v : Module.Basis ι ℚ (ZmultiplesCarrier n)) {a : ZmultiplesCarrier n} (h : ∀ i, subIsSymm (v i) a = 0) :
    a = 0 := by
  have : (linearMapBilinForm_3 n).flip a = 0 := v.ext h
  have k := fun i => (dotProductCommEq_6 a (basisInProof_5 n i)).trans (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (basisIdentity a i).1.symm.trans ((k _).trans neg_zero))
    (funext fun i => neg_eq_zero.1 ((basisIdentity a i).2.symm.trans ((k _).trans neg_zero)))

end subgroupInProof_3
