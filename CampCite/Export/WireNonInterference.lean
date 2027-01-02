import CampCite.CTR13.Plan
import CampCite.Export.WireCodec
import CampCite.Export.WireDispatch

namespace CampCite.Export

open CampCite.Core
open CampCite.CTR13

/-- CTR 13th omits publisher place: varying `publisherPlace` cannot affect the kernel record. -/
theorem wireToCtrRecord_ignores_publisherPlace (w : WireRecord)
    (p1 p2 : Option CleanText) :
    wireToCtrRecord { w with publisherPlace := p1 } =
    wireToCtrRecord { w with publisherPlace := p2 } := rfl

theorem wireToCtrRecord_ctrRecordToWire (r : CTRRecord) :
    wireToCtrRecord (ctrRecordToWire r) = r := rfl

/-- Document-level dataflow non-interference for `publisherPlace`. -/
theorem planDocument_ignores_publisherPlace
    (ws : List WireRecord) (w : WireRecord) (p1 p2 : Option CleanText)
    (clusters : List CitationCluster) (listAll strictAcc : Bool)
    (forceAccDoi : Bool := false) :
    planDocument {
      records := ({ w with publisherPlace := p1 } :: ws).map wireToCtrRecord
      clusters := clusters
      listAllAuthorsInRefs := listAll
      strictAccessedDate := strictAcc
      forceAccessedWithDoi := forceAccDoi
    } =
    planDocument {
      records := ({ w with publisherPlace := p2 } :: ws).map wireToCtrRecord
      clusters := clusters
      listAllAuthorsInRefs := listAll
      strictAccessedDate := strictAcc
      forceAccessedWithDoi := forceAccDoi
    } := rfl

theorem decodeStyleRequestVal_vancouver_disjoint_from_ctr13 (doc : CampCite.Vancouver.VancouverDocument) :
    decodeDocumentVal (encodeVancouverDocument doc) = .error (.invalidValue "style" "vancouver") := rfl

theorem decodeStyleRequestVal_mla9_disjoint_from_ctr13 (doc : CampCite.MLA9.MLADocument) :
    decodeDocumentVal (encodeMLADocument doc) = .error (.invalidValue "style" "mla9") := rfl

theorem decodeStyleRequestVal_chicago18_disjoint_from_ctr13 (doc : CampCite.Chicago18.Chicago18Document) :
    decodeDocumentVal (encodeChicago18Document doc) = .error (.invalidValue "style" doc.system.code) := by
  rcases doc with ⟨sys, recs, cls⟩
  cases sys <;> rfl

end CampCite.Export
