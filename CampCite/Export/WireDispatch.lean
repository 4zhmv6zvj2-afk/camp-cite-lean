import CampCite.Core
import CampCite.CTR13.Section
import CampCite.APA7.Section
import CampCite.HarvardAU.Section
import CampCite.IEEE.Section
import CampCite.Vancouver.Section
import CampCite.MLA9.Section
import CampCite.Chicago18.Section
import CampCite.Export.Json
import CampCite.Export.WireCore
import CampCite.Export.WireCodec
import CampCite.Export.WireCodecAPA7
import CampCite.Export.WireCodecHarvardAU
import CampCite.Export.WireCodecIEEE
import CampCite.Export.WireCodecVancouver
import CampCite.Export.WireCodecMLA9
import CampCite.Export.WireCodecChicago18

namespace CampCite.Export

open CampCite.Core
open CampCite.CTR13
open CampCite.APA7
open CampCite.HarvardAU
open CampCite.IEEE
open CampCite.Vancouver
open CampCite.MLA9
open CampCite.Chicago18
open CampCite.Export.WireCore

inductive StyleRequest where
  | ctr13 (doc : CitationDocument)
  | apa7 (doc : APADocument)
  | harvardAU (doc : HarvardAUDocument)
  | ieee (doc : IEEEDocument)
  | vancouver (doc : VancouverDocument)
  | mla9 (doc : MLADocument)
  | chicago18 (doc : Chicago18Document)
  deriving DecidableEq, Repr

def decodeStyleRequestVal (v : JsonVal) : Except WireError StyleRequest := do
  let kvs ← reqObj "document" v
  match objField? kvs "style" with
  | none | some .jnull | some (.jstr "harvard_ctr") =>
    .ctr13 <$> decodeDocumentVal v
  | some (.jstr "apa7") =>
    .apa7 <$> decodeAPADocumentVal v
  | some (.jstr "harvard_au") =>
    .harvardAU <$> decodeHarvardAUDocumentVal v
  | some (.jstr "ieee") =>
    .ieee <$> decodeIEEEDocumentVal v
  | some (.jstr "vancouver") =>
    .vancouver <$> decodeVancouverDocumentVal v
  | some (.jstr "mla9") =>
    .mla9 <$> decodeMLADocumentVal v
  | some (.jstr "chicago_nb") | some (.jstr "chicago_ad") =>
    .chicago18 <$> decodeChicago18DocumentVal v
  | some (.jstr s) =>
    .error (.invalidValue "style" s)
  | some _ =>
    .error (.invalidValue "style" "expected string")

def decodeStyleRequestJson (b : JsonBounds) (raw : String) : Except WireError StyleRequest := do
  let jv ← parseJson b raw
  decodeStyleRequestVal jv

end CampCite.Export
