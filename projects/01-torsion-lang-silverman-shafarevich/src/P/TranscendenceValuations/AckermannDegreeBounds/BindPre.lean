import P.TranscendenceValuations.DualDerivationBases.DataAt
set_option autoImplicit false

namespace UniformBoundedness.ModelEmbZetaZetaData
open MvPolynomial IntermediateField Filter ValuationHeightToolkit FunctionFieldHeights
noncomputable section
variable {σ : UltrafilterTendstoAtTopRepData}
section
variable {τ k L : Type} [Field k] {a b : τ → MvPolynomial τ k}
theorem matrixEqX_5 [CommRing L] [Algebra k L] (h : ∀ j, bind₁ b (a j) = X j) (x : τ → L) : matrixInProof_44 a (matrixInProof_44 b x) = x :=
  funext fun j => (aevalIdentity_116 b x (a j)).trans (by rw [h, aeval_X])
theorem bindEqG (h : ∀ j, bind₁ b (a j) = X j) (G : MvPolynomial τ k) : bind₁ b (bind₁ a G) = G :=
  (aevalIdentity_116 a b G).symm.trans (by rw [show matrixInProof_44 a b = X from funext h, aeval_X_left_apply])
theorem bindIsHomogeneous (h : ∀ j, (b j).IsHomogeneous 1) {G : MvPolynomial τ k} {e : ℕ} (g : G.IsHomogeneous e) :
    (bind₁ b G).IsHomogeneous e := by
  have := g.aeval b h
  rwa [one_mul] at this
theorem homogeneousComponentEqBind_2 (h : ∀ j, (b j).IsHomogeneous 1) (G : MvPolynomial τ k) (m : ℕ) :
    homogeneousComponent m (bind₁ b G) = bind₁ b (homogeneousComponent m G) := by
  conv_lhs => rw [← sum_homogeneousComponent G, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun n _ => homogeneousComponent_of_mem (bindIsHomogeneous h (homogeneousComponent_isHomogeneous n G)), Finset.sum_ite_eq]
  split_ifs with e
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using e), map_zero]
theorem matrixIdentity_1017 [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) (c : L) (x : τ → L) : matrixInProof_44 b (c • x) = c • matrixInProof_44 b x := by
  rw [matrixIdentity_71 h, pow_one]
theorem matrixEqZero_19 [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) : matrixInProof_44 b (0 : τ → L) = 0 := by
  simpa using matrixIdentity_1017 h (0 : L) 0
theorem aevalMemSubmodule_4 [CommRing L] [Algebra k L] {G : MvPolynomial τ k} (g : G.IsHomogeneous 1) (x : τ → L) :
    aeval x G ∈ Submodule.span k (Set.range x) :=
  (Submodule.span_le (p := (Submodule.span k (Set.range x)).comap (aeval x : _ →ₐ[k] L).toLinearMap)).2
    (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨j, (aeval_X x j).symm⟩) (homogeneousSubmodule_one_eq_span_X.le g)
theorem submoduleMembership_66 [Fintype τ] [Field L] [Algebra k L] {O : ValuationSubring L} (o : Over k O) {x : τ → L} {u : L}
    (h : u ∈ Submodule.span k (Set.range x)) : O.valuation u ≤ valueGroupInProof O x := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact UltrafilterTendstoAtTopRepData.valuationBound_26 O x j
  | zero => simp
  | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
  | smul c _ _ p =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c))).trans p
end

structure SubringIsHomogeneousBindBindData (D : CardSubMembershipCondition σ) where
  (a b F : Fin (D.M + 1) → subringInProof_4 D.M σ.Q)
  ha : ∀ j, (a j).IsHomogeneous 1
  hb : ∀ j, (b j).IsHomogeneous 1
  differentiableOnIdentity : ∀ j, bind₁ b (a j) = X j
  boundedDegreePolynomial : ∀ j, bind₁ a (b j) = X j
  aevalMemSubmodule : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, SubmoduleMatrixCondition (x j)) → ∀ j, SubmoduleMatrixCondition (matrixInProof_44 a x j)
  normLeC : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, SubmoduleMatrixCondition (x j)) → ∀ j, SubmoduleMatrixCondition (matrixInProof_44 b x j)
  I : Ideal (subringInProof_4 D.M σ.Q)
  hI : ∀ G, G ∈ I ↔ bind₁ b G ∈ D.I
  hF : ∀ j, (F j).IsHomogeneous D.δ
  c : σ.Q
  c0 : c ≠ 0
  rel : ∀ j, bind₁ b (F j) - C c * bind₁ D.F (b j) ∈ D.I

namespace SubringIsHomogeneousBindBindData
variable {D : CardSubMembershipCondition σ} (h : SubringIsHomogeneousBindBindData D)
section
variable {L : Type} [CommRing L] [Algebra σ.Q L] {x : Fin (D.M + 1) → L}
theorem aevalEqZero_175 (hx : ∀ G ∈ h.I, aeval x G = 0) : ∀ G ∈ D.I, aeval (matrixInProof_44 h.a x) G = 0 := fun G g =>
  (aevalIdentity_116 _ _ G).trans (hx _ ((h.hI _).2 (by rwa [bindEqG h.differentiableOnIdentity])))
theorem aevalEqZero_63 (hx : ∀ G ∈ D.I, aeval x G = 0) : ∀ G ∈ h.I, aeval (matrixInProof_44 h.b x) G = 0 := fun G g =>
  (aevalIdentity_116 _ _ G).trans (hx _ ((h.hI _).1 g))
theorem centerInvariant (hx : ∀ G ∈ D.I, aeval x G = 0) : matrixInProof_44 h.F (matrixInProof_44 h.b x) = algebraMap σ.Q L h.c • matrixInProof_44 h.b (matrixInProof_44 D.F x) := funext fun j => by
  have := hx _ (h.rel j)
  rw [map_sub, map_mul, aeval_C, ← aevalIdentity_116, ← aevalIdentity_116, sub_eq_zero] at this
  exact this
theorem keyImpl (hx : ∀ G ∈ h.I, aeval x G = 0) : matrixInProof_44 h.a (matrixInProof_44 h.F x) = algebraMap σ.Q L h.c • matrixInProof_44 D.F (matrixInProof_44 h.a x) := by
  have := h.centerInvariant (h.aevalEqZero_175 hx)
  rw [matrixEqX_5 h.boundedDegreePolynomial] at this
  rw [this, matrixIdentity_1017 h.ha, matrixEqX_5 h.differentiableOnIdentity]
end
theorem hom : Hom h.I := fun G g m => (h.hI _).2 (homogeneousComponentEqBind_2 h.hb G m ▸ D.hom _ ((h.hI _).1 g) m)
theorem algebraMapIdentity_18 : ∀ G ∈ h.I, bind₁ h.F G ∈ h.I := fun G g => by
  have e : ∀ G, aeval (Ideal.Quotient.mkₐ σ.Q D.I ∘ X) G = 0 ↔ G ∈ D.I := fun G => by
    rw [← aeval_unique]; exact Ideal.Quotient.eq_zero_iff_mem
  rw [h.hI, ← e, ← aevalIdentity_116, ← aevalIdentity_116, h.centerInvariant fun G => (e G).2]
  exact mvPolynomialIdentity_2 h.hom (h.aevalEqZero_63 fun G g => (aevalIdentity_116 _ _ G).trans ((e _).2 (D.maps G g))) _ G g
def pre : submoduleInProof_22 σ where
  M := D.M
  δ := D.δ
  two := D.two
  f i j := mulEqDiagonal (h.F j) i
  isHomogeneousInProof_7 i j := isHomogeneousInProof_48 (h.hF j) i
  F := h.F
  lim _ := repEqCoeff_2 _
  I := h.I
  prime := by
    have := D.prime
    exact (Ideal.ext h.hI : h.I = D.I.comap (bind₁ h.b)) ▸ Ideal.IsPrime.comap _
  hom := h.hom
  maps := h.algebraMapIdentity_18
  nd x hx z := by
    have e := h.keyImpl hx
    rw [show matrixInProof_44 h.F x = 0 from z, matrixEqZero_19 h.ha] at e
    rw [← matrixEqX_5 h.boundedDegreePolynomial x, D.nd _ (h.aevalEqZero_175 hx) ((smul_eq_zero.1 e.symm).resolve_left h.c0), matrixEqZero_19 h.hb]
theorem matrixMembership_42 {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ h.pre.P) : matrixInProof_44 h.a x ∈ D.P :=
  matrixMembership_26 D.tosubmoduleInProof_22 h.pre h.a h.ha (fun _ v => ⟨h.c, h.c0, h.keyImpl v⟩) hx
    (fun z => hx.1 (by rw [← matrixEqX_5 h.boundedDegreePolynomial x, show matrixInProof_44 h.a x = 0 from z]; exact matrixEqZero_19 h.hb)) (h.aevalEqZero_175 hx.2.1) (h.aevalMemSubmodule x hx.2.2.1)
theorem matrixMemPre {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) : matrixInProof_44 h.b x ∈ h.pre.P :=
  matrixMembership_26 h.pre D.tosubmoduleInProof_22 h.b h.hb (fun _ v => ⟨h.c⁻¹, inv_ne_zero h.c0, (eq_inv_smul_iff₀ h.c0).2 (h.centerInvariant v).symm⟩) hx
    (fun z => hx.1 (by rw [← matrixEqX_5 h.differentiableOnIdentity x, show matrixInProof_44 h.b x = 0 from z]; exact matrixEqZero_19 h.ha)) (h.aevalEqZero_63 hx.2.1) (h.normLeC x hx.2.2.1)
theorem zModIff {x : Fin (D.M + 1) → σ.Q} (hx : matrixInProof_44 h.a x ∈ D.P) : x ∈ h.pre.P := matrixEqX_5 h.boundedDegreePolynomial x ▸ h.matrixMemPre hx
def existsMvPolynomialIdeal : CardSubMembershipCondition σ where
  tosubmoduleInProof_22 := h.pre
  κ := D.κ
  pos := D.pos
  dim := by
    have s : Function.Surjective ((Ideal.Quotient.mkₐ σ.Q D.I).comp (bind₁ h.b)) :=
      (Ideal.Quotient.mkₐ_surjective σ.Q D.I).comp fun G => ⟨_, bindEqG h.differentiableOnIdentity G⟩
    exact ((Ideal.quotientEquivAlgOfEq σ.Q (Ideal.ext fun G => (h.hI G).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective s)).trdeg_eq.trans D.dim
  adjoinLeSubmodule x hx := by
    obtain ⟨e, he⟩ := D.adjoinLeSubmodule _ (h.matrixMembership_42 hx)
    refine ⟨e * h.c⁻¹, h.zModIff ?_⟩
    have := (matrixIdentity_1017 h.ha (e * h.c⁻¹) (matrixInProof_44 h.F x)).trans (congrArg _ (h.keyImpl hx.2.1))
    rw [smul_smul, show e * h.c⁻¹ * algebraMap σ.Q σ.Q h.c = e from inv_mul_cancel_right₀ h.c0 e] at this
    exact this ▸ he
  dense G e g n :=
    let ⟨x, hx, z⟩ := D.dense _ e (bindIsHomogeneous h.hb g) fun m => n ((h.hI G).2 m)
    ⟨_, h.matrixMemPre hx, fun y => z ((aevalIdentity_116 h.b x G).symm.trans y)⟩
theorem tendstoGtCompletion (c : D.SubgroupIndexCondition) : h.existsMvPolynomialIdeal.SubgroupIndexCondition := by
  refine ⟨fun G g l => ?_, fun L _ _ x e u hu hvImpl => ?_⟩
  · exact (bindEqG h.boundedDegreePolynomial G).symm.trans (by rw [c.1 _ ((h.hI G).1 g) (bindIsHomogeneous h.hb l), map_zero]; rfl)
  have s : ∀ j, x j ∈ Submodule.span σ.Q (Set.range (matrixInProof_44 h.a x)) := fun j =>
    congrFun (matrixEqX_5 h.boundedDegreePolynomial x) j ▸ aevalMemSubmodule_4 (h.hb j) (matrixInProof_44 h.a x)
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun j => aevalMemSubmodule_4 (h.ha j) x) (c.2 L (matrixInProof_44 h.a x) (le_antisymm (fun G g => ?_)
    (h.aevalEqZero_175 e.ge)) u (adjoin_le_iff.2 (Set.range_subset_iff.2 fun j => ?_) hu) fun O o =>
      (hvImpl O o).trans (Finset.sup_le fun j _ => submoduleMembership_66 o (s j)))
  · exact bindEqG h.differentiableOnIdentity G ▸ (h.hI _).1 (e.le ((aevalIdentity_116 h.a x G).symm.trans g))
  · exact (Submodule.span_le (p := Subalgebra.toSubmodule (adjoin σ.Q (Set.range (matrixInProof_44 h.a x))).toSubalgebra)).2 (subset_adjoin _ _) (s j)
end SubringIsHomogeneousBindBindData

theorem natDegreeNeEval (D : CardSubMembershipCondition σ) (a b : Fin (D.M + 1) → subringInProof_4 D.M σ.Q) (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (differentiableOnIdentity : ∀ j, bind₁ b (a j) = X j) (boundedDegreePolynomial : ∀ j, bind₁ a (b j) = X j)
    (aevalMemSubmodule : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, SubmoduleMatrixCondition (x j)) → ∀ j, SubmoduleMatrixCondition (matrixInProof_44 a x j))
    (normLeC : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, SubmoduleMatrixCondition (x j)) → ∀ j, SubmoduleMatrixCondition (matrixInProof_44 b x j)) : ∃ h : SubringIsHomogeneousBindBindData D, h.a = a ∧ h.b = b :=
  ⟨⟨a, b, fun j => bind₁ a (bind₁ D.F (b j)), ha, hb, differentiableOnIdentity, boundedDegreePolynomial, aevalMemSubmodule, normLeC, D.I.comap (bind₁ b), fun _ => Iff.rfl, fun j => bindIsHomogeneous ha (by
    have := (hb j).aeval D.F (isHomogeneousInProof D.tosubmoduleInProof_22)
    rwa [mul_one] at this), 1, one_ne_zero, fun j => by rw [bindEqG differentiableOnIdentity, map_one, one_mul, sub_self]; exact zero_mem _⟩, rfl, rfl⟩

end
end UniformBoundedness.ModelEmbZetaZetaData
