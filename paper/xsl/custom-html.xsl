<?xml version="1.0" encoding="UTF-8"?>
<xsl:stylesheet
    xmlns:xsl="http://www.w3.org/1999/XSL/Transform"
    version="1.0">

  <!-- Import the core PreTeXt HTML conversion and add/override templates.
       PLACEHOLDER: paper-init rewrites this href from paper.toml [build]
       pretext_core_xsl. See docs/HTML-FEATURES.md for the portable-import
       follow-up (the goal is to stop hardcoding an absolute path). -->
  <xsl:import href="core-local/html.xsl"/>
  <xsl:param name="numbering.equations.level" select="'0'"/>

  <xsl:variable name="author-metadata"
                select="document('../content/authors.xml', /)/author-metadata"/>

  <!-- Inject the UI enhancement layer (slider + notation hovers) into every page.
       html.*.extra only emit the <script>/<link> tags; the files must be copied
       into the web output dir as a build step (see docs/HTML-FEATURES.md). -->
  <xsl:param name="html.css.extra" select="'detail-ui.css paper-style.css'"/>
  <xsl:param name="html.js.extra"  select="'detail-ui.js'"/>

  <!-- PLACEHOLDER: paper-init sets these from paper.toml [inputs]
       (docs root '../lean/', default project name). -->
  <xsl:param name="lean.docs.root" select="'../lean/'"/>
  <xsl:param name="lean.docs.default.project" select="'NonarchimedeanScottishBook'"/>
  <xsl:param name="lean.docs.suffix" select="'#doc'"/>

  <!-- PreTeXt includes a Runestone Academy logo in its standard footer even
       when Runestone services are disabled.  This site is built with
       PaperForge, so replace that unrelated attribution at the template level;
       doing this here also prevents the external Runestone image being fetched. -->
  <xsl:template name="runestone-link">
    <a class="paperforge-link"
       href="https://github.com/roed-math/paperforge"
       title="PaperForge">Built with PaperForge</a>
  </xsl:template>

  <!-- tex2ptx supplies “References” as an explicit title, while PreTeXt also
       supplies it as the specialised division type.  Render it only once. -->
  <xsl:template match="references" mode="heading-content">
    <span class="title">
      <xsl:apply-templates select="." mode="title-full"/>
    </span>
  </xsl:template>

  <xsl:template match="references" mode="tooltip-text">
    <xsl:choose>
      <xsl:when test="title">
        <xsl:apply-templates select="." mode="title-plain"/>
      </xsl:when>
      <xsl:otherwise>
        <xsl:apply-templates select="." mode="type-name"/>
      </xsl:otherwise>
    </xsl:choose>
  </xsl:template>

  <!-- Employment status is an author footnote, not PreTeXt's funding
       <support>.  Standard author data remains in source/main.ptx; the
       sidecar (content/authors.xml) supplies only this format-specific
       annotation.  Authors with no footnote record fall through to core. -->
  <xsl:template match="author[@xml:id]" mode="full-info">
    <xsl:variable name="author-id" select="@xml:id"/>
    <xsl:variable name="author-footnote"
                  select="$author-metadata/record[author/@xml:id = $author-id]/author-footnote"/>
    <xsl:choose>
      <xsl:when test="$author-footnote">
        <div class="author">
          <div class="author-name">
            <xsl:apply-templates select="personname"/>
          </div>
          <div class="author-info">
            <xsl:if test="affiliation">
              <xsl:apply-templates select="affiliation"/>
              <xsl:if test="affiliation/following-sibling::*"><br/></xsl:if>
            </xsl:if>
            <xsl:if test="email">
              <xsl:apply-templates select="email"/>
            </xsl:if>
            <div class="author-status-note">
              <sup><xsl:value-of select="$author-footnote/@marker"/></sup>
              <xsl:text> </xsl:text>
              <xsl:apply-templates select="$author-footnote/node()"/>
            </div>
            <xsl:if test="support">
              <div class="author-support"><xsl:apply-templates select="support"/></div>
            </xsl:if>
          </div>
        </div>
      </xsl:when>
      <xsl:otherwise>
        <xsl:apply-imports/>
      </xsl:otherwise>
    </xsl:choose>
  </xsl:template>

  <!-- (1) Inline <lean ref="Namespace.decl">label</lean> -> link to the
       formalization, tagged for a later hover/knowl enhancement. Distinct
       projects get distinct classes (lean-proj-*) so independent
       formalizations are visually distinguishable. A badge carrying
       @nodocs (e.g. a private declaration, which doc-gen4 skips) renders
       as plain text with a tooltip instead of a dead link. -->
  <!-- Prose term links (ingest/prose_terms.py): <termref key="K"> renders
       as a hover span wired by detail-ui.js from the same registry as math
       notation; ptxbg selects the longer "far" hover delay. -->
  <xsl:template match="termref">
    <span class="ptxnotn-{@key} ptxbg"><xsl:apply-templates/></span>
  </xsl:template>

  <!-- Alphabetic bibliography labels (tex2ptx bib-labels option): a
       <biblio label="NSW"> renders [NSW] everywhere core uses the serial
       number - citation text, knowls, and the reference-list marker. -->
  <xsl:template match="biblio[@label]" mode="serial-number">
    <xsl:value-of select="@label"/>
  </xsl:template>

  <xsl:template match="lean">
    <xsl:variable name="proj">
      <xsl:choose>
        <xsl:when test="@project"><xsl:value-of select="@project"/></xsl:when>
        <xsl:otherwise>
          <xsl:value-of select="$lean.docs.default.project"/>
        </xsl:otherwise>
      </xsl:choose>
    </xsl:variable>
    <xsl:choose>
      <xsl:when test="@nodocs">
        <span class="lean-link lean-nolink lean-proj-{$proj}"
              data-lean-ref="{@ref}" data-lean-project="{$proj}"
              title="Associated Lean source: {@ref} in {$proj} ({@nodocs} declaration — no documentation page)">
          <xsl:apply-templates/>
        </span>
      </xsl:when>
      <xsl:otherwise>
        <a class="lean-link lean-proj-{$proj}"
           href="{concat($lean.docs.root, $proj, '/find/?pattern=', @ref, $lean.docs.suffix)}"
           data-lean-ref="{@ref}" data-lean-project="{$proj}"
           title="Associated Lean source: {@ref} in {$proj}">
          <xsl:text>Lean source</xsl:text><xsl:value-of select="substring-after(., 'Lean')"/>
        </a>
      </xsl:otherwise>
    </xsl:choose>
  </xsl:template>

  <!-- (2) Detail tiers: stamp a `detail-level-N` class onto any element that
       carries @detail-level, so the client-side slider can target it. This is
       the single, non-invasive override point; core builds the rest of the
       class list (including `born-hidden-knowl`) via apply-imports. -->
  <xsl:template match="*[@detail-level]" mode="body-css-class">
    <xsl:apply-imports/>
    <xsl:text> detail-level-</xsl:text>
    <xsl:value-of select="@detail-level"/>
  </xsl:template>

  <!-- (2b) Paragraph tiers: core's <p> body hardcodes class="para" and never
       consults body-css-class, but it does call add-lude-parent-class inside
       the class attribute — piggyback on that so <p detail-level="N"> (the
       woven-in proof-detail paragraphs) gets the tier class too. -->
  <xsl:template match="p[@detail-level]" mode="add-lude-parent-class">
    <xsl:apply-imports/>
    <xsl:text> detail-level-</xsl:text>
    <xsl:value-of select="@detail-level"/>
  </xsl:template>

  <!-- This article has no Runestone classroom exercises. The documented
       local-services switch avoids an unnecessary CDN dependency; omit the
       corresponding header rather than emit references to absent bundles. -->
  <xsl:template name="runestone-header"/>
</xsl:stylesheet>
