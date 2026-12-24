import MarkingCover

/-!
Display the graph definitions, compare the theorem to the separate
statement, and report the axioms at each main step of the argument.
-/
namespace TuzaMarking

#print sides
#print support
#print Packing
#print Page
#print Active
#print Multiple
#print Intended

#check (marking : Intended)
#check supported_cover

#print axioms Setup.exchange
#print axioms Fan.same
#print axioms Fan.collision
#print axioms Residual.forced
#print axioms Residual.rigid
#print axioms Residual.mark
#print axioms Witness.impossible
#print axioms Marked.unique
#print axioms cover_bound
#print axioms supported
#print axioms hit
#print axioms marking
#print axioms supported_cover

end TuzaMarking
