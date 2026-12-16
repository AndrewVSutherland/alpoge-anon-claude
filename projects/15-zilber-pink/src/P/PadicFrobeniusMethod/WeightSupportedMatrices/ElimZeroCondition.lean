import P.PadicFrobeniusMethod.WeightSupportedMatrices.YToLoc
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubringCardCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.StdSubmonoid

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.A
open Matrix Dt K
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank submoduleAddSubmonoid MvPolynomialIsHomogeneousCondition_4 EtaleCoordinates)
section
variable {n l m : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
theorem subalgebraMembership {Λ : ChevalleyGroups.LtImpl l} (h2 : IsUnit (2 : A)) (φ : A →+* B) {g : FlipCondition n A} (h : g ∈ ChevalleyGroups.G H Λ ⊤) : g.map φ ∈ ChevalleyGroups.G H Λ ⊤ :=
  (sup_le (ChevalleyGroups.maxBound fun ν u _ _ => Submonoid.mem_comap.2 ((ChevalleyGroups.mapMatrixEqUnits φ ν u).symm ▸ ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem ν trivial trivial)))
    (ChevalleyGroups.monotoneLe fun i a b x _ => Submonoid.mem_comap.2 ((ChevalleyGroups.mapMatrixIdentity_3 φ h2 i x).symm ▸ ChevalleyGroups.leSupRightMvPolynomialMem a b trivial)) :
      ChevalleyGroups.G H Λ ⊤ ≤ (ChevalleyGroups.G H Λ ⊤).comap φ.mapMatrix) h
theorem idealSpan_5 {a : HasDerivAtCondition n m R} (f : A →+* B) {π : A} {x x' : R →+* A} {Y} (h : PrimrecPrimrecRelCondition H a (Ideal.span {π}) x x' Y) :
    PrimrecPrimrecRelCondition H a (Ideal.span {f π}) (f.comp x) (f.comp x') (Y.map f) := by
  obtain ⟨u, q, v, w⟩ := h
  have l : Ideal.span {π} ≤ (Ideal.span {f π}).comap f := (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton_self _)
  refine ⟨fun g => by simpa only [Ideal.mem_comap, map_sub, RingHom.comp_apply] using l (u g), f ∘ q, fun J => by
    simpa only [map_nsmul, map_prod, map_pow, map_sub, RingHom.comp_apply, Function.comp_apply] using congrArg f (v J), fun k => (w k).mono fun N t i j => ?_⟩
  simpa only [Ideal.mem_comap, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul,
    map_apply, RingHom.comp_apply, Function.comp_apply] using
    ((Ideal.pow_right_mono l k).trans (Ideal.le_comap_pow f k)) (t i j)
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P Q P' Q' : Pt e} {y y' : MatrixMvPolynomialCondition D.n ℝ}
  {a u η : FlipCondition D.n (expAevalIdentity p)} {c : EtaleCoordinates e.w C e.s 3} {h : FlipCondition e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (P P' τ τ') in
def ElimZeroCondition : Prop := ∃ c ∈ e.𝒜 3, ∃ x y a E y' u E', ∃ h : FlipCondition e.s.N ℂ, Eq P ⟨y, a, h * E⟩ ∧ a ∈ subgroupZMod D p ∧ c.subringInProof_3 x y E ∧ ExistsSingleSubfieldCondition C y y' u τ ∧
  c.subringInProof_3 (τ'.comp x) y' E' ∧ Eq ⟨y', u * a, h.map τ * E'⟩ P'
theorem ofRealIdentity_8 (s : numberFieldHeight τ P P') (t : Eq P' Q') : numberFieldHeight τ P Q' :=
  let ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s; ⟨c, x, x', h, u, relativeInequalityAtIff v t, w, y', k, k', E, m, l, mulLeftMulIdentity r t⟩
theorem relativeInequalityAtFinrank {x} (u : RelativeInequalityAt P c x h) (g) : RelativeInequalityAt (P.finrankIdentity g) c x (g.map e.K.subtype * h) :=
  let ⟨_, _, _, w, k, o⟩ := mulMemExistsSingle_2 u; relativeInequalityAt u.1 (by rw [Matrix.mul_assoc]; exact finrankIdentity_5 w g) k o
theorem finrankIdentity_69 (s : numberFieldHeight τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (g) : numberFieldHeight τ (P.finrankIdentity g) (P'.finrankIdentity (g.map ψ)) := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  refine ⟨c, x, x', _, relativeInequalityAtFinrank u g, ?_, w, y', k, k', _, m, l, finrankIdentity_5 r _⟩
  rw [Matrix.map_mul, show (g.map e.K.subtype).map τ = (g.map ψ).map e.K.subtype from Matrix.ext fun i j => (co _).symm]
  exact relativeInequalityAtFinrank v _
variable (h3 : 3 < p) (fn : YUCondition) (G : TwoFamGenSymData e τ τ')
include h3 fn G
theorem coprimeMatrixMeasure (s : numberFieldHeight τ P P') (t : SubmoduleSubalgebraMonoConditionData P.y P.a y a) (m : ExistsSingleSubfieldCondition C y y' u τ) : SubmoduleSubalgebraMonoConditionData P'.y P'.a y' (u * a) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, k, l, r⟩ := s; (coprimeMatrix r).symm.trans (matrixIdentityMulAssoc h3 fn t (G.measureInProof_2 h3 k l) m)
theorem matrixInProof_784 (s : ElimZeroCondition P P' τ τ') (s' : ElimZeroCondition Q Q' τ τ') (t : Eq P Q) : Eq P' Q' := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, -, o, r, o', v⟩ := s
  obtain ⟨c₁, m₁, x₁, y₁, a₁, E₁, famZMod_33, u₁, E₁', h₁, w₁, -, o₁, r₁, hScInProof_31, v₁⟩ := s'
  obtain ⟨d, cd, α, hk, (rfl : y₁ = algebraicIndependentEqZero α y), (rfl : a₁ = matrixInProof_10 p α * a), f⟩ := mulLeftMulIdentity (mulIdentityAdjoinIff w) (mulLeftMulIdentity t w₁)
  obtain ⟨k, -, -, j⟩ := yMembershipSubringMatrix h3 m m₁ cd hk o o₁
  obtain rfl : h = h₁ * k.map e.w.V.subtype :=
    gIdentity o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [j, Matrix.mul_assoc])))
  obtain ⟨β, hk', rfl, q⟩ := matrixIdentity_493 h3 fn hk r r₁
  refine mulLeftMulIdentity (mulIdentityAdjoinIff v) (mulLeftMulIdentity ⟨d, cd, β, hk', rfl, ?_, ?_⟩ v₁)
  · change u₁ * _ = _ * (u * a)
    rw [← mul_assoc, ← q, mul_assoc]
  · change _ * E₁' * _ = _ * E'
    rw [Matrix.mul_assoc, G.sg c m c₁ m₁ d α β x x₁ y y' u u₁ E E₁ E' E₁' _ hk o o₁ r r₁ q o' hScInProof_31 j, Matrix.map_mul, Matrix.mul_assoc]
theorem ringHomSubtype (s : numberFieldHeight τ P P') : ElimZeroCondition P P' τ τ' := by
  obtain ⟨c, x, x', h, u, v, w, -⟩ := id s
  obtain rfl : x' = τ'.comp x := RingHom.ext fun f => Subtype.ext ((w f).trans (G.co _).symm)
  obtain ⟨y, a, E, t, k, o⟩ := mulMemExistsSingle_2 u
  obtain ⟨z, b, F, t', k', o'⟩ := mulMemExistsSingle_2 v
  obtain ⟨y', j, r⟩ := G.ex (yMembership_3 (subringMatrix_2 o))
  obtain ⟨γ, g, (rfl : z = _), (rfl : b = _)⟩ := ((coprimeMatrixMeasure h3 fn G s (coprimeMatrix t) r).symm.trans (coprimeMatrix t')).subMembership h3 (mulMemExistsSingle r.1 k) k'
  exact ⟨c, u.1, x, y, a, E, y', j, _, h, t, k.1, o, r, subringInProof_75 g o', mulLeftMulIdentity (coprimeOneLeftCoprimeMatrix g rfl rfl (Matrix.mul_assoc _ _ _)) (mulIdentityAdjoinIff t')⟩
theorem existsDerivation {x} (u : RelativeInequalityAt P c x h) : ∃ P', numberFieldHeight τ P P' ∧ RelativeInequalityAt P' c (τ'.comp x) (h.map τ) := by
  obtain ⟨y, a, E, t, k, o⟩ := mulMemExistsSingle_2 u
  obtain ⟨y', j, r⟩ := G.ex (yMembership_3 (subringMatrix_2 o))
  obtain ⟨E', o'⟩ := G.on u.1 o r
  obtain ⟨z, i, r'⟩ := G.ex (yMembership_3 u.2.1.1)
  obtain ⟨F, s⟩ := existsCoprimeOneLeftAdjoinIff (P := ⟨y', j * a, h.map τ * E'⟩) (matrixIdentityMulAssoc h3 fn (coprimeMatrix t) r' r)
  obtain ⟨-, w, m, l⟩ := r'
  have v := relativeInequalityAt (h := h.map τ) u.1 coprimeOneLeftAdjoinIff (mulMemExistsSingle r.1 k) o'
  exact ⟨_, ⟨c, x, _, h, u, v, fun f => G.co _, z, w, i, F, m, l, s⟩, v⟩
theorem aIdentity_58 (s : numberFieldHeight τ P P') (s' : numberFieldHeight τ Q Q') (t : Eq P Q) : Eq P' Q' := matrixInProof_784 h3 fn G (ringHomSubtype h3 fn G s) (ringHomSubtype h3 fn G s') t
theorem relativeInequalityAt_32 {x} (s : numberFieldHeight τ P P') (u : RelativeInequalityAt P c x h) : RelativeInequalityAt P' c (τ'.comp x) (h.map τ) :=
  let ⟨_, r, v⟩ := existsDerivation h3 fn G u; relativeInequalityAtIff v (aIdentity_58 h3 fn G r s coprimeOneLeftAdjoinIff)
theorem existsDerivationMatrix (n : modularFormCard D p) (s : numberFieldHeight τ P P') (g : η ∈ subgroupZMod D p) : numberFieldHeight τ (P.existsDetNatAbs η) (P'.existsDetNatAbs η) := by
  obtain ⟨c, m, x, y, a, E, y', u, E', h, w, k, o, r, o', v⟩ := ringHomSubtype h3 fn G s
  obtain ⟨_, _, _, t⟩ := existsRelativeInequalityAt_3 h3 n m (mulAssocFinrankIdentity w η) (mulMemSubgroupZMod k g) o
  obtain ⟨_, s', -⟩ := existsDerivation h3 fn G t
  exact ofRealIdentity_8 s' (matrixInProof_784 h3 fn G (ringHomSubtype h3 fn G s') ⟨c, m, x, y, a * η, E, y', u, E', h, mulAssocFinrankIdentity w η, mulMemSubgroupZMod k g, o, r, o',
    by rw [← mul_assoc]; exact mulAssocFinrankIdentity v η⟩ coprimeOneLeftAdjoinIff)
theorem yMembershipCoprimeMatrix (s : numberFieldHeight τ P P') (s' : numberFieldHeight τ Q Q') (t : KillingFormToSubmoduleCondition P Q) : KillingFormToSubmoduleCondition P' Q' := by
  obtain ⟨P₁, Q₁, w, w', k, t⟩ := t
  obtain ⟨_, _, _, _, u, -⟩ := id s
  obtain ⟨_, _, _, _, u', -⟩ := id s'
  obtain ⟨y', i, r⟩ := G.ex (yMembership_3 (coprimeMatrixIntegrableGt w u.2.1).1)
  obtain ⟨z', j, r'⟩ := G.ex (yMembership_3 (coprimeMatrixIntegrableGt w' u'.2.1).1)
  refine polynomialIdentityEqIdeal (coprimeMatrixMeasure h3 fn G s (coprimeMatrix w) r) (coprimeMatrixMeasure h3 fn G s' (coprimeMatrix w') r') (mulMemExistsSingle r.1 k) fun M m c => ?_
  obtain ⟨γ, g, sp, cg⟩ := t M m c
  obtain ⟨z, v, r₁, q⟩ := G.natDegreeNeEval h3 m c r' (yMembership_3 (powZeroInProof sp))
  have hCopy := mulMemExistsSingle (kMemExistsSingle h3 (matrixMembership_2 g)) k
  obtain ⟨γ', g', rfl, f⟩ := (matrixIdentityMulAssoc h3 fn ⟨1, _, Nat.coprime_one_left p, subMembershipAddIff g, (arithmeticActionMulIdentity _ _).symm, rfl⟩ r r₁).subMembership h3 (mulMemExistsSingle r.1 k)
    (mulMemExistsSingle r₁.1 hCopy)
  exact ⟨γ', g', G.sp M m c _ _ _ _ v j r₁ r' q sp, f ▸ expSym_2 (expSym_7 (fun _ => existsSingleNormNonneg hCopy) q) (mulSubZeroLeOne (fun _ => existsSingleNormNonneg r'.1) cg)⟩
theorem subringInProof_217 (s : numberFieldHeight τ P P') (s' : numberFieldHeight τ Q Q') (t : subringInProof_13 P Q) : subringInProof_13 P' Q' := by
  obtain ⟨r, c, x, x', h, φ, π, Y, u, v, w, t⟩ := t
  refine ⟨yMembershipCoprimeMatrix h3 fn G s s' r, c, _, _, _, φ, τ' π, Y.map τ', ?_, relativeInequalityAt_32 h3 fn G s' v, by rwa [G.co, G.nu], idealSpan_5 τ' t⟩
  rw [show (Y.map τ').map e.w.V.subtype = (Y.map e.w.V.subtype).map τ from Matrix.ext fun i j => G.co _, ← Matrix.map_mul]
  exact relativeInequalityAt_32 h3 fn G s u
theorem measureCoprimeMatrix (G' : TwoFamGenSymData e τ₂ τ₂') (s : numberFieldHeight τ P P') (s' : numberFieldHeight τ₂ P' Q') : numberFieldHeight (τ.trans τ₂) P Q' := by
  obtain ⟨c, x, x', h, u, v, w, y', k, k', E, m, l, r⟩ := s
  have t := G.measureInProof_2 h3 m l
  obtain ⟨z, j, t'⟩ := G'.ex t.X.2
  obtain ⟨F, f⟩ := existsCoprimeOneLeftAdjoinIff (coprimeMatrixMeasure h3 fn G' s' (coprimeMatrix r).symm t').symm
  obtain ⟨-, k₂, m₂, l₂⟩ := t.mul t'
  exact ⟨c, x, _, h, u, relativeInequalityAt_32 h3 fn G' s' v, fun f => (G'.co _).trans (congrArg τ₂ (w f)), z, k₂, _, F, m₂, l₂, by
    rw [mul_assoc]; exact f⟩
theorem toRingHomSubtype_2 (s : numberFieldHeight τ P P') (ψ : e.K ≃+* e.K) (co : ∀ a, (ψ a : ℂ) = τ a) (cm : ∀ a, ψ (e.σ a) = e.σ (ψ a)) {h b} (t : intermediateFieldMatrix P h b) :
    intermediateFieldMatrix P' (h.map ψ) (b.map ψ) := by
  obtain ⟨g, c, x, u, φ, _, l, ⟨Y, t, rfl⟩, f⟩ := t
  let χ : e.W →+* e.W := (ψ.toRingHom.comp e.W.subtype).codRestrict e.W fun a =>
    (e.valuationLePow_2 _).2 (((congrArg e.v.ν (co a)).trans (G.nu _)).trans_le ((e.valuationLePow_2 _).1 a.2))
  have t' := idealSpan_5 χ t
  rw [map_natCast, show χ.comp (e.toRingHomSubtype.comp x) = e.toRingHomSubtype.comp (χ.comp x) from RingHom.ext fun r => Subtype.ext (cm _)] at t'
  refine ⟨subalgebraMembership two_ne_zero.isUnit ψ.toRingHom g, c, χ.comp x, ?_, φ, _, l, ⟨_, t', Matrix.map_mul (f := χ)⟩, ?_⟩
  · rw [show e.ι.comp (χ.comp x) = τ'.comp (e.ι.comp x) from RingHom.ext fun r => Subtype.ext ((co _).trans (G.co (e.ι (x r))).symm),
      show (h.map ψ).map e.K.subtype = (h.map e.K.subtype).map τ from Matrix.ext fun i j => co _]
    exact relativeInequalityAt_32 h3 fn G s u
  have := congrArg (Matrix.map · ψ) f
  simp only [Matrix.map_mul (f := ψ)] at this
  rw [show (h.map ψ).map e.σ = (h.map e.σ).map ψ from Matrix.ext fun i j => (cm _).symm]
  exact this.trans (Matrix.ext fun i j => (map_mul ψ _ _).trans (congrArg (· * _) (map_natCast ψ p)))
omit h3 fn G
theorem selGrp (grp : AddSubgroupMatrixCondition) (fn : YUCondition) : RelativeInequalityAtSubringCondition := fun D C g selImpl => by
  obtain ⟨c1, -, grp⟩ := grp D C g selImpl
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, MvPolynomialIdealCondition, subgroupInProof_6, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := powEqAlgebraMap h3 fn subgroupInProof_6
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (existsDerivation h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨aIdentity_58 h3 fn G s s', yMembershipCoprimeMatrix h3 fn G s s', subringInProof_217 h3 fn G s s'⟩, fun η g => existsDerivationMatrix h3 fn G (subringCover MvPolynomialIdealCondition) s (G2 g),
    finrankIdentity_69 s _ (co f), fun P'' s' => by rw [pow_succ']; exact measureCoprimeMatrix h3 fn G G' s s', fun h b => toRingHomSubtype_2 h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
theorem isHomogeneousEqSum (grp : AddSubgroupMatrixCondition) (fn : YUCondition) : PrimesLogCondition := fun D C g selImpl =>
  let ⟨c, _, grp⟩ := grp D C g selImpl
  ⟨c + 3, by omega, fun p _ e he hc f => let ⟨_, G⟩ := (powEqAlgebraMap (by omega) fn (grp p e he (by omega)).2.2.2.1).2 f; G.isNonarchimedeanFactorial⟩

end PureShimura.PadicFrobenius.A
