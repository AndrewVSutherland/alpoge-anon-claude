import Statements.ClassGroupsAndFields
import P.AbcPolynomialMethod.TangentProximityBounds.CountsSixExponentials

set_option smartUnfolding false in
theorem ClassGroupsAndFieldsProof.definitions_agree :
    @ClassGroupsAndFields.AbcStatement.tower = @_root_.AbcStatement.tower ∧
    @ClassGroupsAndFields.CountingFields.Subfields = @_root_.CountingFields.Subfields ∧
    @ClassGroupsAndFields.CountingFields.AtMost = @_root_.CountingFields.AtMost ∧
    @ClassGroupsAndFields.CountingFields.index = @_root_.CountingFields.index ∧
    @ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith = @_root_.CountingFields.UnramifiedOutsideWith ∧
    @ClassGroupsAndFields.CountingFields.DiscriminantMultiplicityWith = @_root_.CountingFields.DiscriminantMultiplicityWith ∧
    @ClassGroupsAndFields.CountingFields.NearlyLinearWith = @_root_.CountingFields.NearlyLinearWith ∧
    @ClassGroupsAndFields.CountingFields.MalleUpperWith = @_root_.CountingFields.MalleUpperWith ∧
    @ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith = @_root_.CountingFields.ClassGroupTorsionWith ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith = @_root_.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith = @_root_.Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith = @_root_.Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith = @_root_.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith = @_root_.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant = @_root_.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials = @_root_.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith = @_root_.ExplicitBounds.CountingFieldsBounds.AllCountsWith ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst = @_root_.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem ClassGroupsAndFieldsProof.statement_eq_proof_type :
    ClassGroupsAndFields.Statement = ((type_of% @ExplicitBounds.CountingFieldsBounds.TowerConstants.countsFiveExponentials_unconditional) ∧ (type_of% @ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials)) :=
  rfl

set_option smartUnfolding false in
theorem ClassGroupsAndFieldsProof.theoremProved : ClassGroupsAndFields.Statement :=
  ClassGroupsAndFieldsProof.statement_eq_proof_type.mpr ⟨ExplicitBounds.CountingFieldsBounds.TowerConstants.countsFiveExponentials_unconditional, ExplicitBounds.CountingFieldsBounds.TowerConstants.countsSixExponentials⟩
